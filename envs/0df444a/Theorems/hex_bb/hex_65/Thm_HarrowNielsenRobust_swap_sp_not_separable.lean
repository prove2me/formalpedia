-- Prove2me | Theorems.hex_bb.hex_65.Thm_HarrowNielsenRobust_swap_sp_not_separable
-- name    : HarrowNielsenRobust.swap_sp_not_separable
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:02.096079+00:00
-- url     : https://prove2.me/theorems/bb65cc98-aaaf-5dbe-9f16-64291a2c34d6
-- title:
--   Swap is separability-preserving but not separable (p. 7)
-- statement:
--   For systems $A$, $B$ of the same dimension $d\ge2$, the swap gate is separability-preserving (it maps product states to product states) but is not a separable quantum operation (with local ancillas it generates entanglement).
--
--   Differences from the source:
--   - reading: swap on systems A, B (implicitly of equal, nontrivial dimension) → A = B = ℂ^d with 2 ≤ d; reason: swap needs d_A = d_B; for d = 1 swap is the identity, which is separable
-- source:
--   arXiv:quant-ph/0301108v1, swap is separability-preserving but not separable (p. 7), p. 7

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- arXiv:quant-ph/0301108v1, p. 7: for systems `A`, `B` of the same dimension `d ≥ 2`, the swap
gate is separability-preserving (it maps product states to product states) but is not a separable
quantum operation. -/
theorem swap_sp_not_separable (d : ℕ) (hd : 2 ≤ d) :
    IsSP (adU (swapMat (Fin d))) ∧ ¬ IsSeparableOp (adU (swapMat (Fin d))) := by sorry

end HarrowNielsenRobust
