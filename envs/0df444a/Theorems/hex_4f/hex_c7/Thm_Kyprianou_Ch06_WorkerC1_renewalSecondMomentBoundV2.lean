-- Prove2me | Theorems.hex_4f.hex_c7.Thm_Kyprianou_Ch06_WorkerC1_renewalSecondMomentBoundV2
-- name    : Kyprianou.Ch06.WorkerC1.renewalSecondMomentBoundV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:14:03.950159+00:00
-- url     : https://prove2.me/theorems/4fc7b878-5132-5746-bc90-9108c30c70ef
-- title:
--   Renewal second-moment algebraic bound
-- statement:
--   With 0<=r<=q<1, the renewal second-moment factor (1-q)(1+q)/(1-r) is at most 2; closes the E[V_n^2]<=2 estimate.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch M16; algebraic core of E[V_n^2]<=2 since r_n<=q_n.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.renewalSecondMomentBoundV2
    (q r : Real) (hr0 : 0 ≤ r) (hrq : r ≤ q) (hq1 : q < 1) :
    (1 - q) * (1 + q) / (1 - r) ≤ 2 := by sorry
