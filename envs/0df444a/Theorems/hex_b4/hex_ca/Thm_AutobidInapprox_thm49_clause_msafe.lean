-- Prove2me | Theorems.hex_b4.hex_ca.Thm_AutobidInapprox_thm49_clause_msafe
-- name    : AutobidInapprox.thm49_clause_msafe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:03:23.325661+00:00
-- url     : https://prove2.me/theorems/b4ca7796-46bd-5736-abcd-9fae5bd2d282
-- title:
--   Theorem 4.9 reduction: $m_{\mathrm{safe},C}=(1-\mu)M/(1+\epsilon)$ for every clause autobidder
-- statement:
--   This is the first step of the proof of Theorem 4.9, carried out on the full reduction instance.
--
--   Consider the welfare reduction instance of Theorem 4.9. It consists of the label assignment gadgets scaled by $\eta$, and, for every clause $C$, a clause autobidder $C$ and an incumbent clause autobidder $J_C$ competing as in Table 5 for a clause item and an incumbent clause item. Assume $\eta>0$, $K>0$, $\epsilon>0$, $1+\epsilon<M$, and that the label set is nonempty. Then for every clause $C$ and every $\mu$,
--
--   $$
--   m_{\mathrm{safe},C} \;=\; (1-\mu)\,\frac{M}{1+\epsilon}, \qquad\text{equivalently}\qquad m_{\mathrm{safe},C}\cdot\frac{1+\epsilon}{M} = 1-\mu .
--   $$
--
--   Here $m_{\mathrm{safe},C}=(1-\mu)\sup\{m\ge1 : [1,m]\text{ is pacing dominated for }C\}$ (Definitions 4.6 and 4.7).
--
--   Consequently, Item 2 of Definition 4.7 ($m_C^{(t)}\ge m_{\mathrm{safe},C}$) forces every clause autobidder to bid at least $1-\mu$ on its incumbent clause item in every round. This is the first sentence of the proof of Theorem 4.9, and it drives the analysis of the incumbent's RoS constraint.
--
--   The interval $[1,m]$ is pacing dominated for $C$ exactly when $m<M/(1+\epsilon)$. Below that multiplier, $C$ can never match the incumbent's bid of at least $1$ on the incumbent clause item. On its clause item it outbids the active labels, who bid at most $1$, even at multiplier $1$. Every other item is valued positively by some other autobidder but not by $C$, so $C$ never wins it. All autobidders of the reduction are present, unlike in the isolated clause gadget.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (p. 34, first paragraph: m_safe,C = (1-mu)M/(1+eps)), Definitions 4.6-4.7 (pp. 20-21), Table 5 (p. 16)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Safe multiplier of a clause autobidder in the Theorem 4.9 reduction** (arXiv:2602.09110v1,
proof of Theorem 4.9, p. 34: "Item 2 of Definition 4.7 implies that the clause autobidder always
bids at least `1 − μ` for the corresponding incumbent clause item. In particular,
`m_{safe,C} = (1 − μ) M/(1 + ε)`"). In the full reduction instance `wcspInstance` with `η, K > 0`,
`ε > 0`, `1 + ε < M` and a nonempty label set, the safe multiplier of every clause autobidder is
`(1 − μ) M/(1 + ε)`, and at that multiplier it bids exactly `1 − μ` on its incumbent clause item. -/
theorem thm49_clause_msafe (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε μ : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hM : 1 + ε < M) (c : ι) :
    (wcspInstance d L ι cl η M K ε).msafe μ (Sum.inr (c, 0)) = (1 - μ) * (M / (1 + ε)) ∧
      (wcspInstance d L ι cl η M K ε).msafe μ (Sum.inr (c, 0)) * ((1 + ε) / M) = 1 - μ := by
  sorry

end AutobidInapprox
