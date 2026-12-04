-- Prove2me | Theorems.hex_58.hex_0e.Thm_GlobalTheory_CompanionTheory_PolySes_dX_eq
-- name    : GlobalTheory.CompanionTheory.PolySes.dX_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:56:08.037597+00:00
-- url     : https://prove2.me/theorems/580e4d65-e35f-5004-af0b-85619f808679
-- title:
--   Poly Ses: d X eq
-- statement:
--   The Poly Ses construction uses the d X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean#L156-L162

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

theorem GlobalTheory.CompanionTheory.PolySes.dX_eq (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r) (h₄ : Q.Crit b (r - 1)) {T : C}
    (x : sqM (a r) (b r) (Q.P T)) (z : sqM (a (r - 1)) (b (r - 1)) (Q.P T)) (c : ℕ →₀ Φ.A.obj T)
    (hx : x.1 = Ideal.Quotient.mk _ (ev Q T c)) (hz : z.1 = Ideal.Quotient.mk _ (ev Q T (sh c))) :
    dX Q h₁ h₂ h₃ h₄ T x = z := by sorry
