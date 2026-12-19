-- Prove2me | Theorems.hex_71.hex_61.Thm_AutobidInapprox_seq_revenue_le_welfare_sharp
-- name    : AutobidInapprox.seq_revenue_le_welfare_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:37:11.633247+00:00
-- url     : https://prove2.me/theorems/716123c0-0d8f-5304-b8f6-018eb13f6087
-- title:
--   Revenue $=$ welfare $+\,n\beta$ is attained by second-price sequences at every value scale
-- statement:
--   This shows that the additive term in the [revenue–welfare bound for second-price sequences](p2m:theorem/d540e5b0-2b1a-5b9f-9090-47bb9394c062) is attained, at every value scale. That bound says that every second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1) has
--
--   $$
--   \mathrm{Rev}\ \le\ \mathrm{Wel}+|N|\,\beta .
--   $$
--
--   Definition 4.1 uses an **additive** slack $\beta$ (footnote 10), unlike the multiplicative slack of Definition 2.5.
--
--   Let $n\ge2$, $\eta>0$, $\beta\ge0$ and $M\ge1+\beta/\eta$. Let $I$ be the plain instance with $n$ autobidders and $n$ items in which every autobidder values every item at $\eta$. Then there is a one-round second-price sequence $(m,x)$ satisfying the $\beta$-approximate time-average RoS constraints with
--
--   $$
--   \mathrm{Wel}=n\eta\qquad\text{and}\qquad\mathrm{Rev}=n\eta+n\beta .
--   $$
--
--   Here $n\eta$ is the optimal welfare.
--
--   Consequently, $\mathrm{Rev}/\mathrm{Wel}=1+\beta/\eta$. For a fixed additive slack $\beta$, this ratio is unbounded as the value scale $\eta$ tends to $0$, and the revenue exceeds the welfare by $n\beta$, which grows with the number of autobidders. Any revenue-hardness statement for Definition 4.1 with a fixed $\beta$ must therefore control the value scale relative to $\beta$ and the instance size.
--
--   **Formalization Note** All multipliers equal $1+\beta/\eta$, so all bids equal $\eta+\beta$. Autobidder $i$ wins item $i$ and pays $\eta+\beta$ for value $\eta$, which uses exactly the slack $\beta$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.1 (Item 4) and footnote 10 (pp. 18-19)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The additive slack `|N| β` in `seq_revenue_le_welfare` is attained at every value scale**
(arXiv:2602.09110v1, Definition 4.1, Item 4 and footnote 10, pp. 18-19). Let `n ≥ 2`, `η > 0`,
`β ≥ 0` and `M ≥ 1 + β/η`, and let `I` be the plain instance with `n` autobidders and `n` items in
which every autobidder values every item at `η`. Then there is a one-round second-price sequence
satisfying the `β`-approximate time-average RoS constraints whose welfare is `n η` (the optimal
welfare) and whose revenue is `n η + n β`. In particular the ratio revenue/welfare is `1 + β/η`, which
is unbounded as `η → 0` for a fixed `β`. -/
theorem seq_revenue_le_welfare_sharp (n : ℕ) (hn : 2 ≤ n) (η β M : ℝ) (hη : 0 < η)
    (hβ : 0 ≤ β) (hM : 1 + β / η ≤ M) :
    ∃ (m : ℕ → Fin n → ℝ) (x : ℕ → Fin n → Fin n → ℝ),
      (Instance.mk (fun _ _ => η) M (fun _ => 0) (fun _ _ => 0) :
          Instance (Fin n) (Fin n)).IsSecondPriceSeq 1 β m x ∧
      (Instance.mk (fun _ _ => η) M (fun _ => 0) (fun _ _ => 0) :
          Instance (Fin n) (Fin n)).seqWelfare 1 x = n * η ∧
      (Instance.mk (fun _ _ => η) M (fun _ => 0) (fun _ _ => 0) :
          Instance (Fin n) (Fin n)).seqRevenue 1 m x = n * η + n * β := by
  sorry

end AutobidInapprox
