-- Prove2me | Theorems.hex_80.hex_50.Thm_Ad3_SchwartzSpaceL2_PFe_lhs_pure
-- name    : Ad3.SchwartzSpaceL2.PFe.lhs_pure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:41.670515+00:00
-- url     : https://prove2.me/theorems/8050ab9c-f7fa-578f-9a41-4921aa585955
-- title:
--   PFe: lhs pure
-- statement:
--   The PFe construction uses the lhs pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L98-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L98-L134

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e1.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacterInverseIdentitySecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
set_option linter.unusedSectionVars false
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.PFe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.PFe.lhs_pure (hDZ : SDZ) (hWd : SWd) (hTr : STrans) {ψ : AddChar F Circle} (hψ : IsStd ψ)
    {μ₁ μ₂ : Fˣ →* ℂˣ} (h₁ : IsUnit1 μ₁) (h₂ : IsUnit1 μ₂) {f g : F → ℂ} (hf : f ∈ schwartzBruhat F)
    (hg : g ∈ schwartzBruhat F) {c : Fˣ →* ℂˣ} (hc : IsUnit1 c) {s : ℂ} (hs : s.re < 1) :
    Integrable (fun a : Fˣ => W2 ψ μ₁ μ₂ (pt f g) (dg2 a 1 * w0) * (((μ₁ a * μ₂ a * c a)⁻¹ : ℂˣ) : ℂ) *
        mp a (1 / 2 - s)) (multHaar F) ∧
      ∫ a, W2 ψ μ₁ μ₂ (pt f g) (dg2 a 1 * w0) * (((μ₁ a * μ₂ a * c a)⁻¹ : ℂˣ) : ℂ) *
          mp a (1 / 2 - s) ∂multHaar F =
        localZeta g (μ₁ * c)⁻¹ (1 - s) *
          localZeta (fun x => localFourier (selfDualMeasure ψ) ψ (fun y => f (-y)) (-x)) (μ₂ * c)⁻¹ (1 - s) := by sorry
