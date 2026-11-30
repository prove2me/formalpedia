-- Prove2me | Theorems.hex_4a.hex_fe.Thm_NUS_m_lower_bound
-- name    : NUS.m_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:42:59.49032+00:00
-- url     : https://prove2.me/theorems/4afe8e31-15e0-4390-b095-a4d5b86c36b6
-- title:
--   NUS: m lower bound
-- statement:
--   **Theorem 1.2.**  For all sufficiently large primes,
--   `m(p) ≥ c (log p / log log p)²`.  This is also the lower-bound half of the
--   **Corollary**; together with Bedert's construction `m(p) = O((log p)²)`, it gives
--   `m(p) = (log p)^{2+o(1)}`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L164-L178
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Main.lean#L164-L178

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.m_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, Fact p.Prime → p₀ ≤ p →
      c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ m p := by sorry
