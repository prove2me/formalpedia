-- Prove2me | Theorems.hex_69.hex_04.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_cap_tight
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:19:19.591974+00:00
-- url     : https://prove2.me/theorems/69045cee-4aad-527d-9b7b-1f1767abe960
-- title:
--   The bound $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1)\mathrm{Wel}_W$ is tight
-- statement:
--   This result shows that the cap-dependent inefficient-winner refinement of Proposition 2.6 cannot be improved for any cap.
--
--   That refinement states: in an autobidding equilibrium $(m,x)$ of a no-reserve instance with cap $M$ and nonnegative values,
--
--   $$
--   M\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(M-1)\sum_{i\in W}\sum_j x_{ij}v_{ij},
--   $$
--
--   where $W$ is the set of autobidders holding a positive share of some item on which their value is strictly below the item's top value $\max_{i'}v_{i'j}$.
--
--   **Claim.** For every $M\ge1$ there is a valid instance with two autobidders and two items, no reserves and cap $M$, together with an autobidding equilibrium $(m,x)$, such that
--
--   $$
--   \mathrm{Wel}(x)=1,\qquad\mathrm{OPT}=2-\frac1M,\qquad M\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)=(M-1)\sum_{i\in W}\sum_j x_{ij}v_{ij}.
--   $$
--
--   In the witness, autobidder 1 has values $(1/M,\,1-1/M)$ and autobidder 2 has values $(1,0)$. The multipliers are $m=(M,1)$, and autobidder 1 wins both items. Autobidder 1 is the only inefficient winner when $M>1$, and its welfare is $1$. When $M=1$ both sides vanish.
--
--   **Formalization Note** The instance is over `Fin 2`. The set $W$ is encoded by an `if ∃ j, …` indicator inside the sum over autobidders.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The cap-dependent inefficient-winner bound is tight** (Definition 2.1, p. 8, and
Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For every cap
`M ≥ 1` there is a valid no-reserve instance with two autobidders and two items and an autobidding
equilibrium `(m, x)` with welfare `1` and optimal welfare `2 - 1/M` for which
`M (sup_{x*} Wel(x*) - Wel(x)) = (M - 1) Σ_{i inefficient winner} Σ_j x_{ij} v_{ij}`, where `i` is an
inefficient winner if `x_{ij} > 0` for some item `j` with `v_{ij} < max_{i'} v_{i'j}`. -/
theorem welfare_loss_le_inefficient_winners_cap_tight (M : ℝ) (hM1 : 1 ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      I.welfare x = 1 ∧ I.optAllocWelfare = 2 - 1 / M ∧
      I.M * (I.optAllocWelfare - I.welfare x) =
        (I.M - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
