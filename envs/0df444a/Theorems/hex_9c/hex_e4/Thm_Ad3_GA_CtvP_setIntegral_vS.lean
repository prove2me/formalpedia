-- Prove2me | Theorems.hex_9c.hex_e4.Thm_Ad3_GA_CtvP_setIntegral_vS
-- name    : Ad3.GA.CtvP.setIntegral_vS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:51.670511+00:00
-- url     : https://prove2.me/theorems/9ce4ade0-c66c-5b50-a033-c253095a0ed7
-- title:
--   Ctv P: set Integral v S
-- statement:
--   The Ctv P construction uses the set Integral v S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L25-L38

import Definitions.hex_73.hex_a3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_17.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_InverseLowerLeftNeZero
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
open Ad3 Ad3.GA Ad3.GA.CtvP
open Ad3.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap ℚ 𝔸[ℚ]

theorem Ad3.GA.CtvP.setIntegral_vS {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) (hC : ContW) (hM : MajV)
    {W : G3 → ℂ} (hW : W ∈ V) {ι : Type} [Fintype ι] {h : (ι → 𝔸[ℚ]) → G3} (hh : Continuous h)
    {χ : (ι → 𝔸[ℚ]) → ℂ} (hχ : Continuous χ) (hχ1 : ∀ y, ‖χ y‖ = 1) (g : G3) :
    ∫ y in vecDomain ℚ ι, vS W (h y * g) * χ y ∂vecMeasure ℚ ι =
      ∑' q : NQ, ∫ y in vecDomain ℚ ι, W (dia (e2 q.out * sw) * (h y * g)) * χ y ∂vecMeasure ℚ ι := by sorry
