-- Prove2me | Theorems.hex_8c.hex_16.Thm_Ad3_GA_unipotentTranslateContinuity_GL2_swap_embed_commute_middle
-- name    : Ad3.GA.unipotentTranslateContinuity.GL2_swap_embed_commute_middle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:08.029645+00:00
-- url     : https://prove2.me/theorems/8c16b7cc-6357-53d9-b7a8-2e13cfc81bae
-- title:
--   unipotent Translate Continuity: GL2 swap embed commute middle
-- statement:
--   The unipotent Translate Continuity construction uses the GL2 swap embed commute middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L287-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L287-L303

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

theorem Ad3.GA.unipotentTranslateContinuity.GL2_swap_embed_commute_middle (γ : GL (Fin 2) ℚ) (h10 : γ.val 1 0 = 0) (s w : 𝔸[ℚ]) :
    dia (e2 γ * sw) * uni 0 s w =
      uni 0 (𝔞 (γ.val 1 1)⁻¹ * w) (𝔞 (γ.val 0 0 / γ.val 1 1) * s) * dia (e2 γ * sw) := by sorry
