-- Prove2me | Theorems.hex_58.hex_79.Thm_GlobalTheory_CompanionTheory_DisoHm_std0
-- name    : GlobalTheory.CompanionTheory.DisoHm.std0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:37:36.165779+00:00
-- url     : https://prove2.me/theorems/5879b50d-ac1f-5477-8e73-7dc95c158fd4
-- title:
--   Diso Hm: std0
-- statement:
--   The Diso Hm construction uses the std0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L218-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L218-L221

import Mathlib
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
import Definitions.hex_aa.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLiftTensorCompatStatement
import Definitions.hex_95.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBiInf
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

theorem GlobalTheory.CompanionTheory.DisoHm.std0 {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) (T : Q.FullSubcategory) :
    (IdF.top (sP Q).A).S T = (stdI Q (some 0) 0).S T := by sorry
