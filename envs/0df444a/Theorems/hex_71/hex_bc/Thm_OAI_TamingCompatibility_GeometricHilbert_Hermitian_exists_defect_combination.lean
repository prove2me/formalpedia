-- Prove2me | Theorems.hex_71.hex_bc.Thm_OAI_TamingCompatibility_GeometricHilbert_Hermitian_exists_defect_combination
-- name    : OAI.TamingCompatibility.GeometricHilbert.Hermitian.exists_defect_combination
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T23:34:42.68971+00:00
-- url     : https://prove2.me/theorems/71bc97d5-c4e5-4a27-967b-2e5786238a1a
-- title:
--   OAI.TamingCompatibility.GeometricHilbert.Hermitian.exists_defect_combination: intermediate lemma from OpenAI, Taming implies compatibility on four-manifolds
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.TamingCompatibility.taming_implies_compatibility`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Taming implies compatibility on four-manifolds*, OpenAI Math Release, October 6, 2026, result family 342, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.TamingCompatibility.GeometricHilbert.Hermitian.exists_defect_combination` of [lean/OAI/Geometry/TamingCompatibility/Concentration/RadialDefectCombination.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Geometry/TamingCompatibility/Concentration/RadialDefectCombination.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.TamingCompatibility.GeometricHilbert.Hermitian`, with `open ManifoldForms ManifoldHodge ManifoldLocalization GeometricChart ManifoldVolume`, `open Set Filter ComplexMatrix _root_.MeasureTheory EuclideanSobolevOperators RadialPotential`, `open scoped Manifold ContDiff Topology SchwartzMap LineDeriv RealInnerProductSpace`):
--
--   ```lean
--   theorem exists_defect_combination (hR1 : 2*R ≤ 1) :
--       ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ δ ≤ R ∧
--         ∀ s, ∀ hsr : s ∈ Ioc (0:ℝ) (2*R), ∀ b, ∀ hb : b ∈ K₀,
--         ∀ y ∈ K, s+‖y-b‖ < δ → ∀ v : Space,
--         let β := logForm A J α hs ht H Gs p.val (D p) hφ hc hφD hR hsr.1 b
--             ((hcenters b hb).trans (hKU.trans hUD)) +
--           a • sqrtForm A J α hs ht H Gs p.val (D p) hφ hc hφD hR hsr.1 b
--             ((hcenters b hb).trans (hKU.trans hUD))
--         let val := ManifoldForms.pullback β.val (extChartAt Model p.val).symm y
--           ![v,coordinateJ J p.val y v]
--         0 ≤ val ∧
--           2*hermitianDefect (hermitianCenterExtension J p.val (D p) hφ hc hφD b) (y-b) v /
--             (s^2+‖hermitianGraph (hermitianCenterExtension J p.val (D p) hφ hc hφD b) (y-b)‖^2)^2 ≤ val
--   ```
--
--   **Definitions.** The statement is written with `OAI.TamingCompatibility.ManifoldForms.Form`, `OAI.TamingCompatibility.ManifoldForms.Model`, `OAI.TamingCompatibility.ManifoldForms.Space` and `OAI.TamingCompatibility.ManifoldForms.pullback` (definitions bundle `OAIQ239Tc002` of this split); `OAI.TamingCompatibility.ManifoldHodge.coordinateJ`, `OAI.TamingCompatibility.ManifoldLocalization.FiniteCharts` and `OAI.TamingCompatibility.ManifoldVolume.chartDensity` (definitions bundle `OAIQ239Tc003` of this split); `OAI.TamingCompatibility.RadialPotential.hermitianDefect` and `OAI.TamingCompatibility.RadialPotential.hermitianGraph` (definitions bundle `OAIQ239Tc004` of this split); `OAI.TamingCompatibility.GeometricChart.Data`, `OAI.TamingCompatibility.ManifoldForms.smoothForms` and `OAI.TamingCompatibility.GeometricChart.Data.source` (definitions bundle `OAIQ239Tc011` of this split); `OAI.TamingCompatibility.GeometricChart.coordinateWeight`, `OAI.TamingCompatibility.GeometricHilbert.L2`, `OAI.TamingCompatibility.GeometricHilbert.PreL2`, `OAI.TamingCompatibility.GeometricHilbert.antiPre`, `OAI.TamingCompatibility.GeometricHilbert.preL2Add`, `OAI.TamingCompatibility.GeometricHilbert.preL2Inner`, `OAI.TamingCompatibility.GeometricHilbert.preL2Module`, `OAI.TamingCompatibility.GeometricHilbert.preL2Normed` and `OAI.TamingCompatibility.GeometricHilbert.smoothL2` (definitions bundle `OAIQ239Tc014` of this split); `OAI.TamingCompatibility.GeometricChart.hermitianCenterExtension` (definitions bundle `OAIQ239Tc017` of this split); `OAI.TamingCompatibility.GeometricHilbert.Hermitian.logForm` and `OAI.TamingCompatibility.GeometricHilbert.Hermitian.sqrtForm` (definitions bundle `OAIQ239Tc021` of this split); `OAI.TamingCompatibility.GeometricHilbert.antiEnergy`, `OAI.TamingCompatibility.GeometricHilbert.antiToEnergy` and `OAI.TamingCompatibility.GeometricHilbert.energyInclusion` (definitions bundle `OAIQ239Tc025` of this split); `OAI.TamingCompatibility.GeometricHilbert.weakDelta` (definitions bundle `OAIQ239Tc028` of this split); `OAI.TamingCompatibility.GeometricHilbert.harmonicAnti` and `OAI.TamingCompatibility.GeometricHilbert.harmonicAnti_complete` (definitions bundle `OAIQ239Tc034` of this split); `OAI.TamingCompatibility.AlmostComplexStructure`, `OAI.TamingCompatibility.IsSmooth`, `OAI.TamingCompatibility.Model`, `OAI.TamingCompatibility.Space`, `OAI.TamingCompatibility.Tames` and `OAI.TamingCompatibility.TwoForm` (the published bundle `Def_TamingCompatibility`).
--
--   **Used by.** The proof of `OAI.TamingCompatibility.GeometricHilbert.Hermitian.separating_probability_smooth_defect` of this split imports it.
-- source:
--   OpenAI, Taming implies compatibility on four-manifolds, OpenAI Math Release, October 6, 2026, https://github.com/openai/math (result family 342; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Taming-implies-compatibility-on-four-manifolds-October-6-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Geometry/TamingCompatibility/Concentration/RadialDefectCombination.lean (declaration OAI.TamingCompatibility.GeometricHilbert.Hermitian.exists_defect_combination)

import Mathlib
import Definitions.hex_de.hex_87.Def_TamingCompatibility
import Definitions.hex_96.hex_f1.Def_OAIQ239Tc034

section

attribute [-instance] _root_.OAI.TamingCompatibility.GeometricHilbert.hodgeEnergy_complete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

noncomputable section
namespace TamingCompatibility.GeometricHilbert.Hermitian
open ManifoldForms ManifoldHodge ManifoldLocalization GeometricChart ManifoldVolume
open Set Filter ComplexMatrix _root_.MeasureTheory EuclideanSobolevOperators RadialPotential
open scoped Manifold ContDiff Topology SchwartzMap LineDeriv RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space X] [IsManifold Model ∞ X]
  [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (A : FiniteCharts X) (J : AlmostComplexStructure X) (α : TwoForm X)
  (hs : IsSmooth α) (ht : Tames α J)
  (D : ∀ p : A.centers, Data J α ht p.val)
  (hD : ∀ p : A.centers, tsupport (A.partition p) ⊆ (D p).source)
variable (H Gs : antiPre A J α hs ht →ₗ[ℝ] antiPre A J α hs ht)
  (hH : ∀ f, smoothL2 A J α hs ht true (H f).val =
    (harmonicAnti A J α hs ht).starProjection (smoothL2 A J α hs ht true f.val))
  (hweak : ∀ f v, ⟪weakDelta A J α hs ht (antiToEnergy A J α hs ht (Gs f)),
    weakDelta A J α hs ht v⟫ =
    ⟪smoothL2 A J α hs ht true (f-H f).val,energyInclusion A J α hs ht v⟫)
  (B : ℝ) (hB : 0 < B)
  (hdual : ∀ (f : antiPre A J α hs ht) (M : ℝ), 0 ≤ M →
    (∀ v : antiEnergy A J α hs ht,
      |⟪smoothL2 A J α hs ht true f.val,energyInclusion A J α hs ht v⟫| ≤ M*‖v‖) →
    ‖antiToEnergy A J α hs ht (Gs f)‖ ≤ B*M)
variable (p : A.centers) (τ ρ : 𝓢(Space,ℝ)) (U : Set Space)
    (hU : IsOpen U) (hUD : U ⊆ (D p).domain)
    (hτ : ∀ z ∈ U, τ z * coordinateWeight A p z = 1)
    (hρ : ∀ z ∈ U, ρ z = chartDensity J α p.val z)
    {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ (D p).domain)
    (K : Set Space) (hK : IsCompact K) (hKU : K ⊆ U)
    (hφone : ∀ z ∈ K, φ z = 1)
    (R : ℝ) (hR : 0 < R) (K₀ : Set Space) (hK₀ : IsCompact K₀)
    (hcenters : ∀ b ∈ K₀, Metric.closedBall b (2*R) ⊆ K)

include hD hH hweak hB hdual hU hτ hρ hK hφone hK₀ in

theorem exists_defect_combination (hR1 : 2*R ≤ 1) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ δ ≤ R ∧
      ∀ s, ∀ hsr : s ∈ Ioc (0:ℝ) (2*R), ∀ b, ∀ hb : b ∈ K₀,
      ∀ y ∈ K, s+‖y-b‖ < δ → ∀ v : Space,
      let β := logForm A J α hs ht H Gs p.val (D p) hφ hc hφD hR hsr.1 b
          ((hcenters b hb).trans (hKU.trans hUD)) +
        a • sqrtForm A J α hs ht H Gs p.val (D p) hφ hc hφD hR hsr.1 b
          ((hcenters b hb).trans (hKU.trans hUD))
      let val := ManifoldForms.pullback β.val (extChartAt Model p.val).symm y
        ![v,coordinateJ J p.val y v]
      0 ≤ val ∧
        2*hermitianDefect (hermitianCenterExtension J p.val (D p) hφ hc hφD b) (y-b) v /
          (s^2+‖hermitianGraph (hermitianCenterExtension J p.val (D p) hφ hc hφD b) (y-b)‖^2)^2 ≤ val := by
  sorry
end TamingCompatibility.GeometricHilbert.Hermitian

end
end

end OAI
end
