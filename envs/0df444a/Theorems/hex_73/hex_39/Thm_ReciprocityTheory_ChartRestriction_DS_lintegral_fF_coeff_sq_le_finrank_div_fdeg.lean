-- Prove2me | Theorems.hex_73.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_lintegral_fF_coeff_sq_le_finrank_div_fdeg
-- name    : ReciprocityTheory.ChartRestriction.DS.lintegral_fF_coeff_sq_le_finrank_div_fdeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:13.800081+00:00
-- url     : https://prove2.me/theorems/73396dac-7185-5ab0-a70c-45e0616c3a47
-- title:
--   DS: lintegral f F coeff sq le finrank div fdeg
-- statement:
--   The DS construction uses the lintegral f F coeff sq le finrank div fdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SumNormAdjointSqEqHsOp.lean#L160-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SumNormAdjointSqEqHsOp.lean#L160-L166

import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
import Definitions.hex_8b.hex_f6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumNormAdjointSqEqHsOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.lintegral_fF_coeff_sq_le_finrank_div_fdeg {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {T : KType ε (lowK ε lam)}
    {j : T.V →L[ℂ] H} (hF : FData ε lam σ T j) {d : ℝ} (hd : Formalism.MainNotions.S.IsFdeg (muCD ε) σ d) :
    ENNReal.ofReal (cPQ ε) *
        ∫⁻ z : PCoord ε → ℂ, ENNReal.ofReal (‖⟪T.w, fF ε lam T (pmat z) T.w⟫_ℂ‖ ^ 2 * Jac z) ≤
      ENNReal.ofReal ((Module.finrank ℂ T.V : ℝ) / d) := by sorry
