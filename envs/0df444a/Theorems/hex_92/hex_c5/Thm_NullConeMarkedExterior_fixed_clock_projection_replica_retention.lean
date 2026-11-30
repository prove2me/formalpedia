-- Prove2me | Theorems.hex_92.hex_c5.Thm_NullConeMarkedExterior_fixed_clock_projection_replica_retention
-- name    : NullConeMarkedExterior.fixed_clock_projection_replica_retention
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T01:41:07.422948+00:00
-- url     : https://prove2.me/theorems/92c54d91-6b52-558b-8ac9-34d9f52f7600
-- title:
--   Fixed-clock projection bounds for replica moments and normalized purity
-- statement:
--   For a finite complex amplitude matrix V and an orthogonal projector E, let G = V* V and R = V* E V, where V* denotes the adjoint. The loss G − R is exactly the Gram matrix of (1 − E)V. Assume the loss is at most δG in positive-semidefinite order, with 0 ≤ δ < 1 and positive trace of G. The real trace of R lies between (1 − δ) times the original trace and the original trace. Its real square trace lies between (1 − δ)² times the original square trace and the original square trace. Its normalized purity lies between (1 − δ)² times the original purity and the original purity divided by (1 − δ)².
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Matrix MatrixOrder ComplexOrder

theorem NullConeMarkedExterior.fixed_clock_projection_replica_retention {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (E : Matrix m m ℂ) (V : Matrix m n ℂ) (δ : ℝ)
    (hE : Eᴴ = E) (hE2 : E * E = E) (hδ : 0 ≤ δ ∧ δ < 1)
    (hz : 0 < (Matrix.trace (Vᴴ * V)).re)
    (hloss : (δ • (Vᴴ * V) - (Vᴴ * V - Vᴴ * E * V)).PosSemidef) :
    let G := Vᴴ * V
    let R := Vᴴ * E * V
    let z := (Matrix.trace G).re
    let z' := (Matrix.trace R).re
    let x := (Matrix.trace (G * G)).re
    let x' := (Matrix.trace (R * R)).re
    G - R = ((1 - E) * V)ᴴ * ((1 - E) * V) ∧
      (1 - δ) * z ≤ z' ∧ z' ≤ z ∧
      (1 - δ)^2 * x ≤ x' ∧ x' ≤ x ∧
      (1 - δ)^2 * (x / z^2) ≤ x' / z'^2 ∧
      x' / z'^2 ≤ (x / z^2) / (1 - δ)^2 := by
  sorry
