-- Prove2me | Theorems.hex_a5.hex_6e.Thm_Formalism_L2_Th1_F_ModifiedSigmaBounds_sigma_sub_id_bound
-- name    : Formalism.L2.Th1.F.ModifiedSigmaBounds.sigma_sub_id_bound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:54:35.071338+00:00
-- url     : https://prove2.me/theorems/a56e094b-d2bc-4ff5-acdc-5d4a9affb47e
-- title:
--   Modified Sigma Bounds: sigma sub id bound
-- statement:
--   The Modified Sigma Bounds construction uses the sigma sub id bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/SgStar.lean#L116-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/SgStar.lean#L116-L140

import Definitions.hex_c5.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaZeroLogDerivative
import Definitions.hex_1d.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_SigmaConv
import Definitions.hex_d9.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_SgStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Filter
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open ModifiedSigmaBounds
open Formalism.L2.Th1.F.ModifiedSigmaBounds
open SigmaConv

theorem Formalism.L2.Th1.F.ModifiedSigmaBounds.sigma_sub_id_bound (hs : SigmaSummable) (L : PeriodPair) :
    ∃ K r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → ‖wSigma L z - z‖ ≤ K * ‖z‖ ^ 4 := by sorry
