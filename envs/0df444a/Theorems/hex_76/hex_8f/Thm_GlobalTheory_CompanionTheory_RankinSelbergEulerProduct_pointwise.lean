-- Prove2me | Theorems.hex_76.hex_8f.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_pointwise
-- name    : GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.pointwise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:57.989564+00:00
-- url     : https://prove2.me/theorems/768fe9c7-dcba-52a0-803d-d08f96266d73
-- title:
--   Rankin Selberg Euler Product: pointwise
-- statement:
--   The Rankin Selberg Euler Product construction uses the pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L197-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergEulerProductPartial.lean#L197-L214

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.pointwise (hB : B0) (hM : M0) (hm : Mod N ω W μ₁ μ₂ φ₀)
    (hE : ∀ g : G2, W g = W (realEmb (realPart g)) *
      ∏ᶠ v : Pl, W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v g)) {S : Finset Pl}
    (hS : ∀ v, pOf v ∣ N → v ∈ S) (c : HeckeCharacter ℚ) {x : ∀ v : S, Qv v.1} {h : G2} (hxh : IsUn S x h)
    (s : ℂ) {κ : G2} (hκ : ∀ v, finAt v κ ∈ integralGL (Qv v) 2) (a : (InfiniteAdeleRing ℚ)ˣ) (b : Afˣ) :
    W (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b)) 1 * κ) * conj (W (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, b)) 1 * κ * h)) *
        (c.toIdele ((IdeleGroup.prodEquiv ℚ).symm (a, b)) : ℂ) * modPow ((IdeleGroup.prodEquiv ℚ).symm (a, b)) (s - 1) =
      ((fun y => W (realEmb y) * conj (W (realEmb y)))
          (realPart (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, 1)) 1 * κ)) *
        (GodementSection.infChar c a : ℂ) * ((GodementSection.infMod a : ℝ) : ℂ) ^ (s - 1)) *
      ((∏ v : S, Aloc μ₁ μ₂ φ₀ c s S x κ v (lf v.1 b)) * ∏ᶠ v : {v : Pl // v ∉ S}, Gloc μ₁ μ₂ c s v.1 (lf v.1 b)) := by sorry
