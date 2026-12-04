-- Prove2me | Theorems.hex_c3.hex_7e.Thm_GlobalTheory_CompanionTheory_DisoHm_local_bij
-- name    : GlobalTheory.CompanionTheory.DisoHm.local_bij
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:36:24.132802+00:00
-- url     : https://prove2.me/theorems/c37ef45c-f088-5ec6-bb79-989d741979d3
-- title:
--   Diso Hm: local bij
-- statement:
--   The Diso Hm construction uses the local bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L73-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemBiInf.lean#L73-L134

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

theorem GlobalTheory.CompanionTheory.DisoHm.local_bij (hLoc : DH.LocCmpq) (hPA : DH.PolyAll) (hPT : KH.PolyTf) (hCA : DH.ChartAlg) (hCP : DH.ChartP)
    (hCG : DH.ChartGood) (h : OL l O) {W : X.Opens} {d : ℕ} (c : Coord q W d) (s : ℕ) (hd : d < s) (m : ℕ)
    (hQ : ∀ T, TO q l s {W} T → Good (l := l) T m)
    (hP : ∀ T, St (⊤ : ObjectProperty (Thick (Lm h q m))) {W} ((GF h (TO q l s {W}) m hQ).obj T)) (j : ℕ) :
    Function.Bijective ((gP h (TO q l s {W}) m hQ (St ⊤ {W}) hP).pull j) := by sorry
