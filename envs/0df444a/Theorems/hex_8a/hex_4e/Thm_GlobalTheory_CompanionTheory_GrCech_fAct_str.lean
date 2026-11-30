-- Prove2me | Theorems.hex_8a.hex_4e.Thm_GlobalTheory_CompanionTheory_GrCech_fAct_str
-- name    : GlobalTheory.CompanionTheory.GrCech.fAct_str
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:31.152403+00:00
-- url     : https://prove2.me/theorems/8a4ebd2a-a063-5e40-ab63-d8c840d2d5d7
-- title:
--   Gr Cech: f Act str
-- statement:
--   The Gr Cech construction uses the f Act str property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L257-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubMemOfMk.lean#L257-L262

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
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
  {Q : ObjectProperty (Thick (nlFun (dividedPowersBot O) 0 X q (Ideal.Quotient.mk ⊥)))} (hF : IsFil (sP Q) (sFil Q)) {W : X.Opens}
  (hQ : ∀ T, Q T → InU W T) (r : ℕ)

theorem GlobalTheory.CompanionTheory.GrCech.fAct_str (a : O) (c : HU (grF (nlFun (dividedPowersBot O) 0 X q (Ideal.Quotient.mk ⊥)) r) Q r) :
    fAct hF hQ r (strV q W a) c = a • c := by sorry
