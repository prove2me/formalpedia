-- Prove2me | Theorems.hex_a2.hex_44.Thm_AutobidInapprox_capped_surplus_bounds_reserves
-- name    : AutobidInapprox.capped_surplus_bounds_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:06:54.698927+00:00
-- url     : https://prove2.me/theorems/a244ebe1-9418-5ad5-ac64-781187184efc
-- title:
--   Capped-surplus PoA and revenue bounds with reserves and signals (full allocation)
-- statement:
--   This result extends the capped-surplus forms of Proposition 2.6 to autobidding equilibria with arbitrary reserve prices and signals, provided every item is sold.
--
--   Let $(m,x)$ be an autobidding equilibrium on an instance with nonnegative values and cap $M$, with arbitrary item reserve prices and bidder-specific signals (Remark 2.2, Definition 3.16). Suppose every item is fully allocated. Let
--
--   $$
--   \mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})
--   $$
--
--   be the surplus of the autobidders at the cap. Then
--
--   1. $\mathrm{OPT}+\mathrm{cs}\le2\,\mathrm{Wel}(x)$;
--   2. $M\,\mathrm{OPT}+(M-1)\,\mathrm{cs}\le(2M-1)\,\mathrm{Wel}(x)$;
--   3. $M\,\mathrm{OPT}\le(2M-1)\,\mathrm{Rev}(x)+M\,\mathrm{cs}$.
--
--   The capped surplus thus measures how far the equilibrium is from the worst case of each bound.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Remark 2.2, Definition 3.16 (p. 17), and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Capped-surplus price-of-anarchy and revenue bounds with arbitrary reserve prices and
signals** (Definition 2.1, p. 8, Remark 2.2 and Definition 3.16, p. 17, of arXiv:2602.09110v1,
with the argument of Proposition 2.6, p. 9, and its proof in Section A.1, p. 26). Let `(m, x)` be an
autobidding equilibrium, with arbitrary item reserve prices and bidder signals, on an instance with
nonnegative values and cap `M`, and suppose every item is fully allocated. With
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij})` the surplus of the autobidders at the cap,
1. `OPT + cs ≤ 2 Wel(x)`,
2. `M · OPT + (M - 1) cs ≤ (2M - 1) Wel(x)`,
3. `M · OPT ≤ (2M - 1) Rev(x) + M cs`. -/
theorem capped_surplus_bounds_reserves {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare +
        ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      2 * I.welfare x ∧
    I.M * I.optAllocWelfare +
        (I.M - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * I.M - 1) * I.welfare x ∧
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.revenue m x +
        I.M * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
