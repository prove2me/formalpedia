-- Prove2me | Theorems.hex_7c.hex_a3.Thm_Formalism_L2_LamCM_sum_log_norm_embeddings
-- name    : Formalism.L2.LamCM.sum_log_norm_embeddings
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:05:11.03167+00:00
-- url     : https://prove2.me/theorems/7ca32a1b-a491-4b64-af7d-7b7964ec136d
-- title:
--   Lam CM: sum log norm embeddings
-- statement:
--   The Lam CM construction uses the sum log norm embeddings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ValuationLeOfEqAlgebraMap.lean#L104-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ValuationLeOfEqAlgebraMap.lean#L104-L112

import Definitions.hex_7f.hex_06.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementA
import Definitions.hex_93.hex_32.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementB
import Definitions.hex_61.hex_a4.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ValuationLeOfEqAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LamCM
open NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors ComplexOrder
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.L2.LamCM.sum_log_norm_embeddings {k : K} (hk : k ≠ 0) :
    ∑ σ : K →+* ℂ, Real.log ‖σ k‖ =
      Real.log ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ k) : ℚ) : ℝ) := by sorry
