-- Prove2me | Theorems.hex_5a.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_ptsIntegral_pencil_5ef12320a81f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_ptsIntegral_pencil_5ef12320a81f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:04.762169+00:00
-- url     : https://prove2.me/theorems/5a46c234-61a1-4ca4-b709-8dfc36921e58
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil pts Integral pencil 5ef12320a81f: P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil pts Integral pencil 5ef12320a81f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil pts Integral pencil 5ef12320a81f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pts Pencil pts Integral pencil 5ef12320a81f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L142-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/POmNPolyPencil.lean#L142-L159

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_a8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPolyPencil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.PtsPencil
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_ptsIntegral_pencil_5ef12320a81f {e : ℕ} {Q : Ideal (MRing ι)} (hQ : IsArithVar Q (e + 1))
    {α β : ((Σ k, ι k) → ℂ) → ℝ} (hα : ∀ Ψ, IsC2AlongSheets (e := e) Q Ψ α)
    (hβ : ∀ Ψ, IsC2AlongSheets (e := e) Q Ψ β) (g : ((Σ k, ι k) → ℂ) → ℝ)
    (hint : ∀ Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ), IsGoodProj Q Ψ → ∀ i ∈ Finset.range (e + 1),
      Integrable (fun y => ∑ᶠ w ∈ fibre Q Ψ y, sheetDensity Q Ψ (mixW α β i) g y w))
    (a b : ℝ) {φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ} (hφ : ∀ j, ∀ z ∈ mcPts Q, φ j z = a * α z + b * β z) :
    ptsIntegral Q φ g = ∑ i ∈ Finset.range (e + 1),
      (e.choose i : ℝ) * b ^ i * a ^ (e - i) * ptsIntegral Q (mixW (e := e) α β i) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PtsPencil».«ptsIntegral_pencil» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PtsPencil_ptsIntegral_pencil_5ef12320a81f
