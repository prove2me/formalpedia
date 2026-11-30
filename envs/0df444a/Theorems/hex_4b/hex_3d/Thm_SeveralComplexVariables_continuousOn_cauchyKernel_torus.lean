-- Prove2me | Theorems.hex_4b.hex_3d.Thm_SeveralComplexVariables_continuousOn_cauchyKernel_torus
-- name    : SeveralComplexVariables.continuousOn_cauchyKernel_torus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:46.932085+00:00
-- url     : https://prove2.me/theorems/4b3de6b2-7d74-56ee-afdd-5c254aac7a53
-- title:
--   Several Complex Variables: continuous On cauchy Kernel torus
-- statement:
--   Higher Cauchy kernels are jointly continuous in the interior evaluation point and
--   the contour parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L129-L141
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L129-L141

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]

theorem SeveralComplexVariables.continuousOn_cauchyKernel_torus {c : Fin d → ℂ} {R : Fin d → ℝ}
    (hR : ∀ i, 0 < R i) (m : Fin d → ℕ) :
    ContinuousOn (fun p : (Fin d → ℂ) × (Fin d → ℝ) =>
      cauchyKernel m p.1 (torusMap c R p.2)) (polydiscWithRadii c R ×ˢ univ) := by sorry
