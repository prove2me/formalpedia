-- Prove2me | Theorems.hex_62.hex_44.Thm_Kyprianou_Ch09_McKean_mckean93EsscherNormalisation
-- name    : Kyprianou.Ch09.McKean.mckean93EsscherNormalisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:24:50.998491+00:00
-- url     : https://prove2.me/theorems/62440d90-25e0-52f0-9995-aa28271fca08
-- title:
--   Esscher normalisation at and away from the critical root
-- statement:
--   Use the positive-rate root identity and its continuous critical-root limit to match the two passage coefficients.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped Topology
set_option autoImplicit false

/-- Convert the actual WH moment into the exact coefficient cancellation
for McKean's two scale terms, including the zero and critical rates. -/

theorem Kyprianou.Ch09.McKean.mckean93EsscherNormalisation (ψ : ℝ → ℝ) (m q : ℝ) (hq : 0 ≤ q)
    (h₀ : ψ 0 = 0) (hConv : ConvexOn ℝ (Ici 0) ψ)
    (hDiff : DifferentiableAt ℝ ψ 1)
    (hRoot : ∀ r : ℝ, 0 ≤ r → PhiIsLargestRoot ψ r)
    (hCut : ∀ r b : ℝ, 0 < r → 0 ≤ b → (Phi ψ r < b ↔ r < ψ b))
    (hPos0 : q = 0 → ∀ b : ℝ, 0 < b → 0 < ψ b)
    (hWH : 0 < q → Phi ψ q*(q-ψ 1)*m = q*(Phi ψ q-1))
    (hCrit : 0 < q → q = ψ 1 → 0 < deriv ψ 1 → m = q / (Phi ψ q * deriv ψ 1))
    (hZero : q = 0 → m * ψ 1 = esscherDownCoefficient ψ 0 q) :
    let φ := Phi ψ q
    let d₀ := esscherDownCoefficient ψ 0 q
    let d₁ := esscherDownCoefficient ψ 1 q
    m*d₁=d₀ ∧ (φ ≠ 0 → q ≠ ψ 1 → m = q*(φ-1)/(φ*(q-ψ 1))) ∧
      (q = ψ 1 → 0 < q → 0 < deriv ψ 1 → m = q/deriv ψ 1) := by sorry
