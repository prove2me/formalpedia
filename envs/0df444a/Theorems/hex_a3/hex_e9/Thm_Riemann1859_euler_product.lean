-- Prove2me | Theorems.hex_a3.hex_e9.Thm_Riemann1859_euler_product
-- name    : Riemann1859.euler_product
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T11:48:56.342216+00:00
-- url     : https://prove2.me/theorems/a3e941c5-3bba-5a86-b038-0739bf868b40
-- title:
--   Euler product for the Riemann zeta function
-- statement:
--   For $\operatorname{Re}s>1$, the Riemann zeta function has the Euler product
--   $$\prod_{p\text{ prime}}\frac1{1-p^{-s}}=\sum_{n=1}^{\infty}\frac1{n^s}.$$
-- source:
--   Workspace proof corpus `prove2me-lean-everything/submitted-solutions/`, with interfaces using Mathlib completed-zeta definitions at revision 0df444a360eaa60ab8c11dca51a86af692955474 (https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries). The reconstructed bundle was validated by compiling all 11 supplied solutions unchanged and comparing their target types directly. Source file: `Solutions/Sol_Riemann1859_euler_product.lean`.

import Definitions.hex_a1.hex_9c.Def_Riemann1859_Defs
import Mathlib

open Riemann1859 Complex Filter Topology

theorem Riemann1859.euler_product (s : ℂ) (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s := by sorry
