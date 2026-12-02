-- Prove2me | Theorems.hex_d6.hex_49.Thm_GeneralizedPerspectiveFunction_JointlyConcaveOn_le_map_integral
-- name    : GeneralizedPerspectiveFunction.JointlyConcaveOn.le_map_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:54:51.552975+00:00
-- url     : https://prove2.me/theorems/d6493549-bc8e-5bf5-b785-17b43a586814
-- title:
--   Jointly Concave On: le map integral
-- statement:
--   Jointly concave Jensen inequality for Bochner integrals in a real Banach space,
--   with a probability measure and closed convex domains.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/GeneralizedPerspectiveFunction/IntegralJensen.lean#L58-L85
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/GeneralizedPerspectiveFunction/IntegralJensen.lean#L58-L85

import Mathlib.Analysis.Convex.Integral
import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_d4.hex_ed.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction_IntegralJensen
set_option autoImplicit true
open MeasureTheory
open GeneralizedPerspectiveFunction

theorem GeneralizedPerspectiveFunction.JointlyConcaveOn.le_map_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {S T : Set E} (hS : Convex ℝ S) (hT : Convex ℝ T)
    (hSc : IsClosed S) (hTc : IsClosed T)
    {f : E → E → ℝ}
    (hf_conc : JointlyConcaveOn S T f)
    (hf_cont : ContinuousOn (Function.uncurry f) (S ×ˢ T))
    {g₁ g₂ : α → E}
    (hg₁ : ∀ᵐ x ∂μ, g₁ x ∈ S)
    (hg₂ : ∀ᵐ x ∂μ, g₂ x ∈ T)
    (hg₁_int : Integrable g₁ μ) (hg₂_int : Integrable g₂ μ)
    (hfg_int : Integrable (fun x => f (g₁ x) (g₂ x)) μ) :
    (∫ x, f (g₁ x) (g₂ x) ∂μ) ≤ f (∫ x, g₁ x ∂μ) (∫ x, g₂ x ∂μ) := by sorry
