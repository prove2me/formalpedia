-- Prove2me | Theorems.hex_8f.hex_75.Thm_GlobalTheory_CompanionTheory_DisoHm_scM_bij
-- name    : GlobalTheory.CompanionTheory.DisoHm.scM_bij
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:35:54.650664+00:00
-- url     : https://prove2.me/theorems/8f75114f-7f18-5305-8a2f-69cac194f68b
-- title:
--   Diso Hm: sc M bij
-- statement:
--   The Diso Hm construction uses the sc M bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L191-L193

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso GlobalTheory.CompanionTheory.DisoHm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}

theorem GlobalTheory.CompanionTheory.DisoHm.scM_bij (h : OL l O) (q : X ⟶ Spec (CommRingCat.of O)) (m : ℕ) (Q : ObjectProperty (Thick (Lm h q m))) (j : ℕ) :
    Function.Bijective ((scM h q m Q).pull j) := by sorry
