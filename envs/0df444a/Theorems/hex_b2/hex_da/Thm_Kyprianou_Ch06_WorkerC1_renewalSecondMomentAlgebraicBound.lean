-- Prove2me | Theorems.hex_b2.hex_da.Thm_Kyprianou_Ch06_WorkerC1_renewalSecondMomentAlgebraicBound
-- name    : Kyprianou.Ch06.WorkerC1.renewalSecondMomentAlgebraicBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:27:57.801093+00:00
-- url     : https://prove2.me/theorems/b2daa669-b2a7-5d5d-93a0-3d7f149b986a
-- title:
--   Algebraic second-moment bound for renewal normalisation
-- statement:
--   For 0≤r≤q<1, (1-q)(1+q)/(1-r)≤2. Isolates the algebraic second-moment estimate for the normalised contact-mesh discounted potential.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; M16 renewal moments E[V]=1, E[V^2]≤2 with r_n≤q_n.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.renewalSecondMomentAlgebraicBound
    (q r : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    (1 - q) * (1 + q) / (1 - r) ≤ 2 := by sorry
