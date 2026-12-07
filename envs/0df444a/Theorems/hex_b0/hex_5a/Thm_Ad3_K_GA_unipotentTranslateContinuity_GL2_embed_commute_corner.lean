-- Prove2me | Theorems.hex_b0.hex_5a.Thm_Ad3_K_GA_unipotentTranslateContinuity_GL2_embed_commute_corner
-- name    : Ad3.K.GA.unipotentTranslateContinuity.GL2_embed_commute_corner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:40.607405+00:00
-- url     : https://prove2.me/theorems/b05adef3-626c-5b72-920d-7173841e3f93
-- title:
--   unipotent Translate Continuity: GL2 embed commute corner
-- statement:
--   The unipotent Translate Continuity construction uses the GL2 embed commute corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L228-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L228-L233

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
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
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.unipotentTranslateContinuity
variable {K : Type} [Field K] [NumberField K]
local notation "𝔞" => algebraMap K 𝔸[K]

theorem Ad3.K.GA.unipotentTranslateContinuity.GL2_embed_commute_corner (γ : GL (Fin 2) K) (s : 𝔸[K]) :
    diaK (e1 K γ) * uni 0 0 s = uni 0 (𝔞 (γ.val 0 1) * s) (𝔞 (γ.val 1 1) * s) * diaK (e1 K γ) := by sorry
