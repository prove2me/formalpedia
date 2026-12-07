-- Prove2me | Theorems.hex_85.hex_d5.Thm_Ad3_GA_unipotentTranslateContinuity_dU_c
-- name    : Ad3.GA.unipotentTranslateContinuity.dU_c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:56.556916+00:00
-- url     : https://prove2.me/theorems/85d56a75-48ba-583e-939f-5cb8c8013188
-- title:
--   unipotent Translate Continuity: d U c
-- statement:
--   The unipotent Translate Continuity construction uses the d U c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L246-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L246-L257

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.GA Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]

theorem Ad3.GA.unipotentTranslateContinuity.dU_c (γ : GL (Fin 2) ℚ) (h11 : γ.val 1 1 = 0) (s : 𝔸[ℚ]) :
    dia (e1 γ) * lowM s = uni (𝔞 (γ.val 0 1 / γ.val 1 0) * s) 0 0 * dia (e1 γ) := by sorry
