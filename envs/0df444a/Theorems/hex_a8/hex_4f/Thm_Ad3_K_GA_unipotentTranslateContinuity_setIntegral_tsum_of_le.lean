-- Prove2me | Theorems.hex_a8.hex_4f.Thm_Ad3_K_GA_unipotentTranslateContinuity_setIntegral_tsum_of_le
-- name    : Ad3.K.GA.unipotentTranslateContinuity.setIntegral_tsum_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:39.199699+00:00
-- url     : https://prove2.me/theorems/a84f2baa-3ba0-5b07-87a5-3e1988daa4f3
-- title:
--   unipotent Translate Continuity: set Integral tsum of le
-- statement:
--   The unipotent Translate Continuity construction uses the set Integral tsum of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L105-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L105-L125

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

theorem Ad3.K.GA.unipotentTranslateContinuity.setIntegral_tsum_of_le {ι : Type*} [Fintype ι] {α : Type*} [Countable α]
    (F : α → (ι → 𝔸[K]) → ℂ) (hc : ∀ q, Continuous (F q)) (b : α → ℝ) (hb : Summable b)
    (hle : ∀ q, ∀ y ∈ vecDomain K ι, ‖F q y‖ ≤ b q) :
    ∫ y in vecDomain K ι, ∑' q, F q y ∂vecMeasure K ι =
      ∑' q, ∫ y in vecDomain K ι, F q y ∂vecMeasure K ι := by sorry
