-- Prove2me | Theorems.hex_9c.hex_e3.Thm_AutobidInapprox_uniform_one_not_responsive
-- name    : AutobidInapprox.uniform_one_not_responsive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:43:39.319642+00:00
-- url     : https://prove2.me/theorems/9ce33ca3-80ab-5823-83ee-a5fc705243ee
-- title:
--   Bidding with multiplier $1$ is RoS-safe and welfare-optimal but not responsive
-- statement:
--   Consider the instance with two autobidders $0,1$ and a single item, valued $a$ by autobidder $0$ and $b$ by autobidder $1$, with multiplier cap $M>1$ and
--
--   $$
--   0<Mb<a .
--   $$
--
--   Let $T\ge1$ and consider the constant sequence of length $T$ in which both autobidders use multiplier $1$ in every round and autobidder $0$ receives the item in every round. Then:
--
--   1. the sequence is a second-price sequence satisfying the **exact** ($\beta=0$) time-average RoS constraints of Definition 4.1;
--   2. its average welfare is $a$, the optimal welfare of the instance;
--   3. for every $\mu<1-1/M$ and all $\alpha,\beta$, the sequence is **not** an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7): autobidder $0$'s safe multiplier is $m_{\mathrm{safe},0}=(1-\mu)M>1$, so Item 2 of Definition 4.7 fails.
--
--   This makes concrete the remark preceding Theorem 1.8: an autobidder that always selects the safe multiplier $1$ satisfies its RoS constraint in every round, yet it violates maximal pacing, which responsive learning sequences rule out through the safe-multiplier requirement.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), remark before Theorem 1.8 (p. 6), Definition 4.1 (pp. 18-19), Definitions 4.6-4.7 (pp. 20-21)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Always bidding with multiplier `1` is RoS-safe but not responsive** (remark before Theorem 1.8
and Definition 4.7, arXiv:2602.09110v1, pp. 6, 21). Two autobidders compete for one item, valued `a`
and `b` with `0 < M b < a` and cap `M > 1`. The constant sequence in which both autobidders use
multiplier `1` and autobidder `0` receives the item is a second-price sequence satisfying the exact
(`β = 0`) time-average RoS constraints (Definition 4.1) with average welfare `a`, the optimum; but for
`μ < 1 − 1/M` it is not an `(α, β, μ)`-approximate responsive learning sequence for any `α, β`,
because autobidder `0`'s multiplier stays below its safe multiplier `(1 − μ) M`. -/
theorem uniform_one_not_responsive (a b M μ α β : ℝ) (ha : 0 < a) (hb : 0 < b) (hM : 1 < M)
    (hab : M * b < a) (hμ : μ < 1 - 1 / M) (T : ℕ) (hT : 1 ≤ T) :
    (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).IsSecondPriceSeq T 0 (fun _ _ => 1)
        (fun _ i _ => if i = 0 then 1 else 0) ∧
    (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).seqWelfare T (fun _ i _ => if i = 0 then 1 else 0) = a ∧
    ¬ (Instance.mk (fun i _ => ![a, b] i) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 2) (Fin 1)).IsResponsive T α β μ (fun _ _ => 1)
        (fun _ i _ => if i = 0 then 1 else 0) := by
  sorry

end AutobidInapprox
