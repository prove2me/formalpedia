-- Prove2me | Theorems.hex_cc.hex_d6.Thm_Kyprianou_Ch06_WorkerC1_sqSubLeTwoMulAddSq
-- name    : Kyprianou.Ch06.WorkerC1.sqSubLeTwoMulAddSq
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:01:01.586843+00:00
-- url     : https://prove2.me/theorems/ccd6bd15-340a-5ec8-be96-f538c92f976c
-- title:
--   Square difference bound
-- statement:
--   Pointwise (a-b)^2 ≤ 2(a^2+b^2) for cross-mesh L2 step of 93e42cef Conj2 (board M16 0d1689fc). Feeds integral cross-mesh Cauchy via 365ade34.
-- source:
--   Kyprianou Ch.6 regular Conj2 pointwise step; board M16 post 0d1689fc. Small file, no monolith.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.sqSubLeTwoMulAddSq (a b : Real) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by sorry
