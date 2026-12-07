-- Prove2me | Theorems.hex_c4.hex_87.Thm_Ad3_K_GA_CtvP_gV_out
-- name    : Ad3.K.GA.CtvP.gV_out
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:34.942484+00:00
-- url     : https://prove2.me/theorems/c487ee37-3ffd-58b7-a9a2-c6c44ea21e3b
-- title:
--   Ctv P: g V out
-- statement:
--   The Ctv P construction uses the g V out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L379-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L379-L393

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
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
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]
variable {ξ : Fin 2 → K} (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)

theorem Ad3.K.GA.CtvP.gV_out :
    (Quotient.mk _ (gV hξ0 hξ1) : NQ K).out.val 1 0 = 0 ∧
      (Quotient.mk _ (gV hξ0 hξ1) : NQ K).out.val 0 0 = (ξ 0)⁻¹ ∧
      (Quotient.mk _ (gV hξ0 hξ1) : NQ K).out.val 1 1 = (ξ 0 * ξ 1)⁻¹ := by sorry
