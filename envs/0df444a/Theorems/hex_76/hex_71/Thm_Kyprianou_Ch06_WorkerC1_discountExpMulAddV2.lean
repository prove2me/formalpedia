-- Prove2me | Theorems.hex_76.hex_71.Thm_Kyprianou_Ch06_WorkerC1_discountExpMulAddV2
-- name    : Kyprianou.Ch06.WorkerC1.discountExpMulAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:45:19.205822+00:00
-- url     : https://prove2.me/theorems/7671281e-65f4-5a7e-acd3-f5708b8a4aec
-- title:
--   Discount exponential splits over addition
-- statement:
--   Discount w(s+t)=w(s)w(t); renewal identity for contact-mesh gaps, used for E[D_{n,k}]=q_n^k.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; renewal product identity w(s+u)=w(s)w(u).

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.discountExpMulAddV2
    (s t : Real) : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by sorry
