-- Prove2me | Theorems.hex_cf.hex_58.Thm_GlobalTheory_CompanionTheory_RankinSelberg_Unfolded_locConst_section
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.locConst_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:52.367674+00:00
-- url     : https://prove2.me/theorems/cf582092-f541-5bfb-a910-a572839dfb23
-- title:
--   Unfolded: loc Const section
-- statement:
--   The Unfolded construction uses the loc Const section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProduct.lean#L49-L58

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b8.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProduct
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Unfolded
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinSelberg.Unfolded.locConst_section (hL : Loc2) (hA : A10) {ψ : ∀ v : Pl, AddChar (Qv v) Circle} (v : Pl) (hψ : IsStd (ψ v))
    (m : Measure (integralGL (Qv v) 2)) [m.IsHaarMeasure] [IsProbabilityMeasure m]
    {μ₁ μ₂ c : (Qv v)ˣ →* ℂˣ} (h₁ : IsUnit1 μ₁) (h₂ : IsUnit1 μ₂) (hc : IsUnit1 c)
    {φ₀ Ψ : (Fin 2 → Qv v) → ℂ} (hφ₀ : SB φ₀) (hΨ : SB Ψ) (x : Qv v) {s : ℂ} (hs : 0 < s.re) :
    IsLocallyConstant (fun g => GodementSectionLocal.localSection c c⁻¹ s Ψ g *
      Av (W2 (ψ v) μ₁ μ₂ φ₀) (fun g => W2 (ψ v) μ₁ μ₂ φ₀ (g * uni2 x)) c s g) := by sorry
