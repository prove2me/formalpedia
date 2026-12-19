-- Prove2me | Theorems.hex_4b.hex_80.Thm_AutobidInapprox_msafe_zero_of_matching
-- name    : AutobidInapprox.msafe_zero_of_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:49:25.629047+00:00
-- url     : https://prove2.me/theorems/4b80bd30-f69c-5eab-a121-25f3a9adf750
-- title:
--   A matching competitor forces $m_{\mathrm{safe}}=0$; label autobidders have $m_{\mathrm{safe}}=0$
-- statement:
--   This theorem identifies when the safe multiplier of Definition 4.7 vanishes. It shows in particular that Item 2 of Definition 4.7 puts no constraint on the label autobidders of the reductions in Section 4.
--
--   Recall (Definition 4.6) that the interval $[1,m_i]$ is *pacing dominated* if some $m_i'\in(m_i,M]$ has the following property: for all multipliers $m_{-i}\in[1,M]^{n-1}$ of the other autobidders, whenever $i$ has a highest bid on an item under $m_i'$, it has the strictly highest bid on that item under multiplier $1$. The safe multiplier is $m_{\mathrm{safe},i}=(1-\mu)\sup m_i$ over pacing-dominated intervals, with $\sup\emptyset=0$.
--
--   **Statement.**
--
--   1. Let $M\ge1$. Suppose autobidder $i$ values item $j$ at $v_{ij}\ge0$, some other autobidder $\tau$ satisfies
--   $$
--   M\,v_{\tau j} = v_{ij},
--   $$
--   and every other autobidder values $j$ at most $v_{ij}$. Then no interval $[1,m_i]$ with $m_i\ge1$ is pacing dominated, and $m_{\mathrm{safe},i}=0$ for every $\mu$.
--   2. In the label assignment gadget (equation (5), Table 1) with $|\Sigma|\ge2$ labels, $\eta\ge0$ and $M\ge1$, every label autobidder has $m_{\mathrm{safe}}=0$ for every $\mu$.
--
--   Part 2 applies because label $\sigma$ values its own item at $\eta M$, while every other label values it at $\eta$ and can bid $M\eta$. The same holds in the full instances of Theorems 4.5 and 4.9, where the remaining autobidders value the label items at $0$. So in those reductions Item 2 of Definition 4.7 constrains only autobidders such as the clause autobidder, whose safe multiplier is $(1-\mu)M/(1+\epsilon)$. The proof of Theorem 4.9 indeed uses Item 2 only for the clause autobidder, to guarantee a bid of at least $1-\mu$ on the incumbent clause item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definitions 4.6 and 4.7 Item 2 (pp. 20-21); label assignment gadget equation (5) and Table 1 (p. 12); proof of Theorem 4.9 (p. 34: Item 2 used for the clause autobidder)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Safe multipliers vanish under a matching competitor** (arXiv:2602.09110v1, Definitions 4.6 and
4.7, pp. 20-21, applied to the label assignment gadget of the reductions of Section 4).
1. In any instance with `M ≥ 1`, if autobidder `i` values item `j` at `v_{ij} ≥ 0`, some other
   autobidder `τ` has `M·v_{τj} = v_{ij}`, and every remaining autobidder values `j` at most
   `v_{ij}`, then no interval `[1, m_i]` with `m_i ≥ 1` is pacing dominated and `m_{safe,i} = 0` for every `μ`.
2. Consequently, in the label assignment gadget with at least two labels, every label autobidder
   has `m_{safe} = 0`: Item 2 of Definition 4.7 puts no constraint on label autobidders. -/
theorem msafe_zero_of_matching :
    (∀ {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (i τ : N) (j : S),
      τ ≠ i → 1 ≤ I.M → 0 ≤ I.val i j → I.M * I.val τ j = I.val i j →
      (∀ k, k ≠ i → k ≠ τ → I.val k j ≤ I.val i j) →
      (∀ mi, 1 ≤ mi → ¬ I.PacingDominated i mi) ∧ ∀ μ, I.msafe μ i = 0) ∧
    ∀ (L : Type) [Fintype L], 2 ≤ Fintype.card L → ∀ (η M K : ℝ), 0 ≤ η → 1 ≤ M →
      ∀ (σ : L) (μ : ℝ), (labelGadget L η M K).msafe μ σ = 0 := by
  sorry

end AutobidInapprox
