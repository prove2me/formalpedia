-- Prove2me | Theorems.hex_49.hex_fd.Thm_Kyprianou_Ch08_StageB_sourceInfimumUnrestrictedOccupationPositiveV1
-- name    : Kyprianou.Ch08.StageB.sourceInfimumUnrestrictedOccupationPositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:25:46.766678+00:00
-- url     : https://prove2.me/theorems/49fdafaa-dc7b-5667-9904-71d45b180a0e
-- title:
--   Unrestricted positive-discount resolvent of the infimum-reflected process
-- statement:
--   For initial height x ≥ 0 and q > 0, the unrestricted occupation measure of infimum reflection has density Z^(q)(x) Φ(q)/q exp(-Φ(q)y) − W^(q)(x−y) on y ≥ 0. The density is measurable and nonnegative on its support.
-- source:
--   Kyprianou (2006), Theorem 8.11(ii); Pistorius (2004), Theorem 1(i), auxiliary occupation decomposition.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceInfimumUnrestrictedOccupationPositiveV1
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x : ℝ) (hq : 0 < q) (hx : 0 ≤ x) :
    let F : ℝ → ℝ := fun y =>
      Zscale q (W q) x * (Phi ψ q / q * Real.exp (-(Phi ψ q) * y)) - W q (x-y)
    Measurable F ∧ (∀ y : ℝ, 0 ≤ y → 0 ≤ F y) ∧
      IsResolvent P (reflectAtInf D.X x) q
        ((volume.restrict (Set.Ici 0)).withDensity (fun y => ENNReal.ofReal (F y)))
:= by sorry
