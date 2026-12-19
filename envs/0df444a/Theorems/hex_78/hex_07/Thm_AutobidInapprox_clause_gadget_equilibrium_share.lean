-- Prove2me | Theorems.hex_78.hex_07.Thm_AutobidInapprox_clause_gadget_equilibrium_share
-- name    : AutobidInapprox.clause_gadget_equilibrium_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:33:09.742338+00:00
-- url     : https://prove2.me/theorems/7807d9a0-2115-51e5-a24c-7d91c603b961
-- title:
--   Equilibrium form of (19): $x_C\ge 1+\epsilon-p_C$ in the clause gadget
-- statement:
--   This theorem is the equilibrium counterpart of inequality (19) in the proof of Theorem 4.9. In an exact autobidding equilibrium of the clause gadget, the clause autobidder's share of the incumbent clause item is controlled by the price it pays for its clause item, with no $\Theta(\epsilon)$ loss and no safe-multiplier condition.
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder and $k\ge0$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $\epsilon>0$ and $1+\epsilon<M$, and let $(m,x)$ be an autobidding equilibrium of the gadget (Definition 2.1). Then $C$ wins the whole clause item, $x_{C,\text{clause}}=1$. Let $p_C$ be its price for that item. The share $x_C := x_{C,\text{inc}}$ of the incumbent clause item satisfies
--   $$
--   x_C \ge 1+\epsilon-p_C \qquad\text{or}\qquad x_C = 1 .
--   $$
--   In particular $x_C\ge 1-p_C$.
--
--   The source proves the time-averaged analogue $\frac1T\sum_t x^{(t)}_C\ge 1-\frac1T\sum_t p^{(t)}_C-\Theta(\epsilon)$ for responsive learning sequences, using Item 3 of Definition 4.7 to handle a clause autobidder with large surplus. In an exact equilibrium, maximal pacing plays that role directly. If the incumbent clause autobidder keeps part of its item, its RoS constraint caps $C$'s bid on that item at $1$, so $C$ is not at $M$, so $C$'s RoS constraint binds. That binding constraint yields the bound.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (pp. 34-36), inequality (19); Table 5 (p. 15); Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Equilibrium form of (19) in the clause gadget** (arXiv:2602.09110v1, proof of Theorem 4.9,
pp. 34-36, inequality (19): `x̄_C ≥ 1 − p̄_C − Θ(ε)`). In every autobidding equilibrium of the clause
gadget (Table 5 with `k` active label autobidders, `1 + ε < M`), the clause autobidder `C = 0` wins
the whole clause item, and its share `x_{C,1}` of the incumbent clause item satisfies
`x_{C,1} ≥ 1 + ε − p_C` or `x_{C,1} = 1`, where `p_C` is the price it pays for the clause item.
No safe-multiplier condition is needed and no `Θ(ε)` loss occurs. -/
theorem clause_gadget_equilibrium_share (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ)
    (heq : (clauseGadget k ε M).IsEquilibrium m x) :
    x 0 0 = 1 ∧ (1 + ε - (clauseGadget k ε M).price m 0 0 ≤ x 0 1 ∨ x 0 1 = 1) := by
  sorry

end AutobidInapprox
