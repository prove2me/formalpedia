-- Prove2me | Theorems.hex_b9.hex_a3.Thm_GlobalTheory_CompanionTheory_PolySes_dX_nat
-- name    : GlobalTheory.CompanionTheory.PolySes.dX_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:56:17.689421+00:00
-- url     : https://prove2.me/theorems/b9a35dae-6903-5b30-b1bb-02cbf0397089
-- title:
--   Poly Ses: d X nat
-- statement:
--   The Poly Ses construction uses the d X nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L236-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L236-L248

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}

theorem GlobalTheory.CompanionTheory.PolySes.dX_nat {d : ℕ} {E : Frame Φ (d + 1)} (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r)
    (h₄ : Q.Crit b (r - 1)) {X Y : Pt E} (φ : X.T ⟶ Y.T) (z : sqM (a r) (b r) (Q.P X.T)) :
    dX Q h₁ h₂ h₃ h₄ Y.T (sqMap (a r) (b r) (Cut.Pmap Q φ) z) =
      sqMap (a (r - 1)) (b (r - 1)) (Cut.Pmap Q φ) (dX Q h₁ h₂ h₃ h₄ X.T z) := by sorry
