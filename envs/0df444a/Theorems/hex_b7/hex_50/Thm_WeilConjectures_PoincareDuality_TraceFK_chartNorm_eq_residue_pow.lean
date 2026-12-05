-- Prove2me | Theorems.hex_b7.hex_50.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_eq_residue_pow
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNorm_eq_residue_pow
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:37.111912+00:00
-- url     : https://prove2.me/theorems/b7508780-e712-5da5-b29b-64f0e2df1985
-- title:
--   The norm of an element of a finite local artinian algebra is determined by its residue
-- statement:
--   Let $B$ be a finite local $K$-algebra of dimension $0$ over a field $K$, $x\in B$ and $r\in K$ with the same residue as $x$. Then $N_{B/K}(x)=r^{[B:K]}$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct

theorem WeilConjectures.PoincareDuality.TraceFK.chartNorm_eq_residue_pow {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    [Module.Finite K B] [IsLocalRing B] [Ring.KrullDimLE 0 B]
    (x : B) (r : K)
    (hr : IsLocalRing.residue B x = IsLocalRing.residue B (algebraMap K B r)) :
    Algebra.norm K x = r ^ Module.finrank K B := by sorry
