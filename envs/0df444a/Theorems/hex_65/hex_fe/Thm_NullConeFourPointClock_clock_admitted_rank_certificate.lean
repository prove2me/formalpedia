-- Prove2me | Theorems.hex_65.hex_fe.Thm_NullConeFourPointClock_clock_admitted_rank_certificate
-- name    : NullConeFourPointClock.clock_admitted_rank_certificate
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T15:20:24.611458+00:00
-- url     : https://prove2.me/theorems/65fe7ec1-e37e-41d8-9a0a-8acb1214dfbd
-- title:
--   Clock-admitted rank from a positive complex overlap margin
-- statement:
--   Let P be a finite-dimensional orthogonal projector onto the admitted space and let V collect the source columns. For a readout matrix R and a real b < 1, assume R ≤ b I + (1 − b) P in positive-semidefinite order. Let G = V†V and D = V†RV. If D − bG is positive definite, the admitted Gram A = V†PV is positive definite and (1 − b)A ≥ D − bG. The projected columns PV are independent, so their rank is the number of source columns and the rank of P is at least that number. Restricting V to any chosen coefficient subspace gives the same certificate on that subspace.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E2

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel

open scoped Matrix MatrixOrder ComplexOrder

theorem NullConeFourPointClock.clock_admitted_rank_certificate {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (P R : Matrix m m ℂ) (V : Matrix m n ℂ) (b : ℝ)
    (hP : Pᴴ = P) (hP2 : P * P = P) (hb : b < 1)
    (hR : (b • (1 : Matrix m m ℂ) + (1 - b) • P - R).PosSemidef)
    (hmargin : (Vᴴ * R * V - b • (Vᴴ * V)).PosDef) :
    let A := Vᴴ * P * V
    let M := Vᴴ * R * V - b • (Vᴴ * V)
    ((1 - b) • A - M).PosSemidef ∧ A.PosDef ∧
      Function.Injective (P * V).mulVec ∧
      (P * V).rank = Fintype.card n ∧ Fintype.card n ≤ P.rank := by
  sorry
