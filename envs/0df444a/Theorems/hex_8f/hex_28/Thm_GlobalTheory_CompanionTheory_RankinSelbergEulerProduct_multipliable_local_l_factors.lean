-- Prove2me | Theorems.hex_8f.hex_28.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_multipliable_local_l_factors
-- name    : GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.multipliable_local_l_factors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:25.641496+00:00
-- url     : https://prove2.me/theorems/8f28c2ea-3c26-5ab9-8012-cae84fcacb0f
-- title:
--   Rankin Selberg Euler Product: multipliable local l factors
-- statement:
--   The Rankin Selberg Euler Product construction uses the multipliable local l factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L267-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L267-L276

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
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
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}

theorem GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.multipliable_local_l_factors (hB : B0) (hE2 : E2) (hm : Mod N ω W μ₁ μ₂ φ₀) (S : Finset Pl)
    (c : HeckeCharacter ℚ) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun v : {v : Pl // v ∉ S} => lf3 (μ₁ v.1 * (μ₂ v.1)⁻¹) (localChar c v.1) s := by sorry
