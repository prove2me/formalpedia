-- Prove2me | Theorems.hex_54.hex_be.Thm_combine_gap_bounds
-- name    : combine_gap_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:05.083766+00:00
-- url     : https://prove2.me/theorems/54bebce8-c277-5be5-85b7-e1bcedaabaa7
-- title:
--   combine gap bounds: combine gap bounds
-- statement:
--   Arithmetic combination of the zeroth- and first-order bounds.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3580-L3599
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3580-L3599

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem combine_gap_bounds {N a c₁ r g h lam Λ ρ : ℝ} (ha : 0 ≤ a) (hc₁ : 0 ≤ c₁)
    (hr : a ^ 2 + c₁ ^ 2 = r ^ 2) (hr0 : 0 ≤ r) (hg : 0 < g) (hh : 0 ≤ h) (hlam : 0 < lam)
    (hΛ : 0 ≤ Λ) (hρ : ρ ≤ lam / 4) (hhs : h * (lam + Λ) * (Λ + ρ) ≤ g * lam / 4)
    (h1 : g * c₁ - h * (Λ + ρ) * r ≤ N) (h2 : h * (lam * a - Λ * c₁ - ρ * r) ≤ N) :
    h * g * lam / (2 * (g + h * (lam + Λ))) * r ≤ N := by sorry
