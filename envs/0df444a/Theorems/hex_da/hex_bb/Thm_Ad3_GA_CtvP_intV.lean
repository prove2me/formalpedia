-- Prove2me | Theorems.hex_da.hex_bb.Thm_Ad3_GA_CtvP_intV
-- name    : Ad3.GA.CtvP.intV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:12.368785+00:00
-- url     : https://prove2.me/theorems/dabb38ff-02d0-5133-8925-766b6f1f5c96
-- title:
--   Ctv P: int V
-- statement:
--   The Ctv P construction uses the int V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L308-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L308-L332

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

theorem Ad3.GA.CtvP.intV {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) (hC : ContW) {W : G3 → ℂ} (hW : W ∈ V)
    {ξ : Fin 2 → ℚ} (g : G3) (γ : GL (Fin 2) ℚ) :
    ∫ y in vecDomain ℚ (Fin 3), W (dia (e2 γ * sw) * (lowM (y 0) * uni 0 (y 1) (y 2) * g)) *
      chiH ξ y ∂vecMeasure ℚ (Fin 3) =
      if γ.val 1 0 = 0 ∧ (γ⁻¹).val 0 0 = ξ 0 ∧ γ.val 0 0 / γ.val 1 1 = ξ 1 then
        W (dia (e2 γ * sw) * g) else 0 := by sorry
