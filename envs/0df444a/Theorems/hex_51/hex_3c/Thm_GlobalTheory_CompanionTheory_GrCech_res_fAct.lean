-- Prove2me | Theorems.hex_51.hex_3c.Thm_GlobalTheory_CompanionTheory_GrCech_res_fAct
-- name    : GlobalTheory.CompanionTheory.GrCech.res_fAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:16.471587+00:00
-- url     : https://prove2.me/theorems/513cb447-bb7b-56d6-8645-e5155665435f
-- title:
--   Gr Cech: res f Act
-- statement:
--   The Gr Cech construction uses the res f Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L197-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L197-L210

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrCech
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ}
  {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
  {Q : ObjectProperty (Thick (nlFun γ p X q κ))} (hF : IsFil (sP Q) (sFil Q)) {W : X.Opens}
  (hQ : ∀ T, Q T → InU W T) (r : ℕ)

theorem GlobalTheory.CompanionTheory.GrCech.res_fAct {Q' : ObjectProperty (Thick (nlFun γ p X q κ))} (hF' : IsFil (sP Q') (sFil Q')) {W' : X.Opens}
    (hQ' : ∀ T, Q' T → InU W' T) (hW : W' ≤ W) (hle : Q' ≤ Q) (f : Γ(X, W)) (c : HU (grF (nlFun γ p X q κ) r) Q r) :
    (resU (grF (nlFun γ p X q κ) r) hle).pull r (fAct hF hQ r f c) =
      fAct hF' hQ' r (rs hW f) ((resU (grF (nlFun γ p X q κ) r) hle).pull r c) := by sorry
