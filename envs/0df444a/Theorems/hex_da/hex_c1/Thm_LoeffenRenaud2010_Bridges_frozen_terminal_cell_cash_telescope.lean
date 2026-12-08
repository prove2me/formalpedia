-- Prove2me | Theorems.hex_da.hex_c1.Thm_LoeffenRenaud2010_Bridges_frozen_terminal_cell_cash_telescope
-- name    : LoeffenRenaud2010.Bridges.frozen_terminal_cell_cash_telescope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:23:38.839593+00:00
-- url     : https://prove2.me/theorems/dac14e42-31a2-5561-99de-c9650fe44ebd
-- title:
--   A discrete stopped cash telescope allows a final cell without payout
-- statement:
--   Telescope the nonterminal cell identities, then compare the pure last transition without any dividend.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic

open scoped BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.frozen_terminal_cell_cash_telescope (n : ℕ) (u : ℕ → ℝ) (endValue : ℝ)
    (drift loss cash : ℕ → ℝ)
    (hstep : ∀ i < n, u (i+1) + loss i = u i + drift i)
    (hCash : ∀ i < n, cash i ≤ loss i)
    (hEnd : endValue ≤ u n + drift n) :
    endValue + (∑ i ∈ Finset.range n, cash i) ≤
      u 0 + (∑ i ∈ Finset.range (n+1), drift i) := by
  sorry
