-- Prove2me | Theorems.hex_b2.hex_09.Thm_QIPBridge_hs_cauchy_schwarz
-- name    : QIPBridge.hs_cauchy_schwarz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-08T23:45:57.958104+00:00
-- url     : https://prove2.me/theorems/b2095d00-c63b-5f59-b2f7-e5fd93c77828
-- title:
--   Cauchy–Schwarz in the Hilbert–Schmidt inner product: $|\tau(\rho A)| \le \|\rho\|\,\|A\|$
-- statement:
--   For any complex matrices $\rho, A$ on a finite index set $d$, the Hilbert–Schmidt inner product obeys Cauchy–Schwarz in the form
--   $$\left|\operatorname{tr}(\rho A)\right| \le \left(\sum_{i,j} |\rho_{ij}|^{2}\right)^{1/2}\left(\sum_{i,j} |A_{ji}|^{2}\right)^{1/2}.$$
--
--   This is the elementary estimate behind the value-from-consistency step of Natarajan–Wright (NEEXP is contained in MIP*, arXiv:1904.13056, Fact 4.31) and of every quantum game rounding argument: for a state $\rho$ with $\|\rho\|_{\mathrm{hs}} \le 1$, the bias $\operatorname{tr}(\rho A)$ on an operator $A$ is at most $\|A\|_{\mathrm{hs}}$, so two measurements whose accept operators differ in Hilbert–Schmidt norm by $\delta$ have acceptance probabilities differing by at most $\sqrt{\delta}$ summed over outcomes.
-- source:
--   Natarajan, Wright, NEEXP is contained in MIP*, arXiv:1904.13056, Fact 4.31 (the measurement-level close-values estimate); the estimate itself is Cauchy–Schwarz for the Hilbert–Schmidt inner product.

import Mathlib

open scoped BigOperators

theorem QIPBridge.hs_cauchy_schwarz {d : Type*} [Fintype d] (rho A : Matrix d d ℂ) :
    ‖(rho * A).trace‖ ≤ Real.sqrt (∑ i, ∑ j, ‖rho i j‖ ^ 2) *
      Real.sqrt (∑ i, ∑ j, ‖A j i‖ ^ 2) := by sorry
