-- Prove2me | Theorems.hex_7b.hex_e0.Thm_PositivityTheory_CW_EigenOrthogonalForm_B_eq_zero
-- name    : PositivityTheory.CW.EigenOrthogonalForm.B_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:53.997625+00:00
-- url     : https://prove2.me/theorems/7be07c45-85da-57e0-8760-dddbee03e730
-- title:
--   Eigen Orthogonal Form: B eq zero
-- statement:
--   The Eigen Orthogonal Form construction uses the B eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SeminormApproximation.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/SeminormApproximation.lean#L29-L39

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_60.hex_b0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SeminormApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open ReciprocityTheory.ChartRestriction.DS (casimirK IsGlRep IsInfUnitary adjSign)
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.EigenOrthogonalForm
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem PositivityTheory.CW.EigenOrthogonalForm.B_eq_zero (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ v y, B (casimirK ε E v) y = B v (casimirK ε E y))
    {μ μ' : ℝ} (hne : μ ≠ μ') {v y : V}
    (hv : casimirK ε E v = (μ : ℂ) • v) (hy : casimirK ε E y = (μ' : ℂ) • y) : B v y = 0 := by sorry
