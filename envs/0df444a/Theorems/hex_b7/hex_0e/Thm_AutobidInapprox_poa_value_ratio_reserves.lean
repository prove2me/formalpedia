-- Prove2me | Theorems.hex_b7.hex_0e.Thm_AutobidInapprox_poa_value_ratio_reserves
-- name    : AutobidInapprox.poa_value_ratio_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:46:53.300283+00:00
-- url     : https://prove2.me/theorems/b70e239d-f955-512d-aee6-65c2fe6f879b
-- title:
--   With reserves and arbitrary signals: $\rho\,\mathrm{OPT}\le(2\rho-1)\mathrm{Wel}$ for fully allocating equilibria
-- statement:
--   This result extends the value-ratio price-of-anarchy bound to autobidding equilibria with arbitrary reserve prices and signals.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). The signals may even exceed the values. Suppose every item is fully allocated, and that the positive values on each item are within a factor $\rho\ge1$ of each other. Then
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\rho-1)\,\mathrm{Rev}(x)
--   \qquad\text{and}\qquad
--   \rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Wel}(x).
--   $$
--
--   So $\mathrm{OPT}/\mathrm{Wel}\le2-1/\rho$, the same bound as without reserves. The full-allocation assumption cannot be dropped: a reserve price can leave a valuable item unsold.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Value-ratio price of anarchy with arbitrary reserve prices and signals** (Definition 2.1,
p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1, with the argument of
Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be an autobidding
equilibrium, with arbitrary item reserve prices and bidder signals, on an instance with nonnegative
values whose positive values on each item are within a factor `ρ ≥ 1` of each other, and suppose
every item is fully allocated. Then `ρ (OPT - Wel(x)) ≤ (ρ - 1) Rev(x)` and
`ρ · OPT ≤ (2ρ - 1) · Wel(x)`. -/
theorem poa_value_ratio_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤ (ρ - 1) * I.revenue m x ∧
      ρ * I.optAllocWelfare ≤ (2 * ρ - 1) * I.welfare x := by
  sorry

end AutobidInapprox
