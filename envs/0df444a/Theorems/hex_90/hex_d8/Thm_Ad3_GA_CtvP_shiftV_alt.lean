-- Prove2me | Theorems.hex_90.hex_d8.Thm_Ad3_GA_CtvP_shiftV_alt
-- name    : Ad3.GA.CtvP.shiftV_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:11.345295+00:00
-- url     : https://prove2.me/theorems/90d87ef8-7f3e-58c5-b01b-5b61ed4837c6
-- title:
--   Ctv P: shift V alt
-- statement:
--   The Ctv P construction uses the shift V alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L245-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/InverseLowerLeftNeZero.lean#L245-L252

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
variable {V : Submodule ℂ (G3 → ℂ)} (hV : WhA V) {W : G3 → ℂ} (hW : W ∈ V) (g : G3)
  (ξ : Fin 2 → ℚ) (γ : GL (Fin 2) ℚ)
include hV hW

theorem Ad3.GA.CtvP.shiftV_alt (y : Fin 3 → 𝔸[ℚ]) (s : 𝔸[ℚ]) :
    fV W g ξ γ (y + Pi.single 2 s) = (adelicChar ℚ (𝔞 ((γ⁻¹).val 1 0) * s) : ℂ) * fV W g ξ γ y := by sorry
