-- Prove2me | Theorems.hex_a4.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_integrable
-- name    : ReciprocityTheory.ChartRestriction.DS.S7.psiM_integrable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:03.886581+00:00
-- url     : https://prove2.me/theorems/a43657a6-18c5-5a56-a62f-70d917216b28
-- title:
--   S7: psi M integrable
-- statement:
--   The S7 construction uses the psi M integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/Integr.lean#L22-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/Integr.lean#L22-L133

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_5b.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrA
import Definitions.hex_78.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Integr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}

theorem ReciprocityTheory.ChartRestriction.DS.S7.psiM_integrable (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : IsMu lam μ)
    (hlam : IsHCParam lam) {h : ℝ} (hgap : GapAtLeast ε lam h) (hq : 1 ≤ q0 ε)
    (ν : Measure (UJ ε)) [ν.IsHaarMeasure] :
    (16 * (n : ℝ) * q0 ε < h → Integrable (fun g : UJ ε => PsiM T μ (toM g)) ν) ∧
    (8 * (n : ℝ) * q0 ε < h → MemLp (fun g : UJ ε => PsiM T μ (toM g)) 2 ν) ∧
    (∀ s : ℝ, 0 ≤ s → 8 * (n : ℝ) * q0 ε + 4 * s * Real.sqrt (2 * q0 ε) < h →
      Integrable (fun g : UJ ε => ‖PsiM T μ (toM g)‖ ^ 2 * hs (toM g) ^ (s / 2)) ν) := by sorry
