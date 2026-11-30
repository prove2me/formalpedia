-- Prove2me | Theorems.hex_d4.hex_81.Thm_MetricTSPSublinear_lemma_9_1_ramF
-- name    : MetricTSPSublinear.lemma_9_1_ramF
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:59.585623+00:00
-- url     : https://prove2.me/theorems/d481c437-4231-5dfa-80e9-1c51d92b9ebc
-- title:
--   Lemma 9.1, RAM layer (representation-level $\widehat\tau$, rational parameters)
-- statement:
--   **The RAM layer of Lemma 9.1 (untimed), for the algorithm with the representation-level $\widehat\tau$ phase.**
--
--   Let $0<\varepsilon\le 10^{-7}$ and $0<a\le a_{\max}(\varepsilon)$ be rational, where $a_{\max}(\varepsilon)=1/(10^{6}\cdot 10^{\lceil 1/\varepsilon\rceil+2})$, and let $P=\mathrm{Par.std}(\varepsilon,a)$ be the standard parameters. Then the algorithm of §9 with parameters $P$, as specified in `MetricTSPSublinear_alg91f`, is realized by a distance-oracle RAM program (`MTSPS9F.RamInterface ε a`). That is, there are an admissible program, constants $C,k$, a number $B(n)$ of coin flips with a measure-preserving decoding of the $B(n)$-bit tapes into the random choices $\omega\in\Omega_P(n)$, a family of implementations $\iota_d$, a query-cost function and budgets $b(n)$ such that for every $n$, every metric $d$ on $\{0,\dots,n-1\}$ with minimum-spanning-tree weight $M$, and every $\widehat M$ with $M\le\widehat M\le 2M$: $\iota_d$ satisfies the laws `MTSPS9F.Impl.Lawful2` for $\widehat M$, and
--   1. $\Pr_\omega[\mathrm{cost}(\omega)>b(n)]\le\tfrac1{12}$;
--   2. on every tape the program, run with the estimate $\widehat M$, outputs $\mathrm{algCut}_{P,d,\widehat M,\iota_d,\mathrm{cost},b(n)}(\omega)$ for the decoded choices $\omega$ and makes at most
--   $$
--   C\,(n+2)^{\,2-a/10}\,\log^k(n+2)
--   $$
--   distance queries.
--
--   Together with the analysis half of Lemma 9.1 this gives the sublinear-query estimator of the metric TSP cost.
--
--   **Formalization Note** This replaces `lemma_9_1_ramE`, whose interface (the laws `pot_real` and `pot_sup`, forcing $\mathrm{pot}(u)=N(u)$, and the $X'$ test against $X$) cannot be met within the query budget, since a program only sees representations of segments (§9.2.2). The running time is not bounded here.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §9 (Algorithm 1 p.34, §9.1–9.3 pp.34–42, representation-level implementation §9.2.2, query accounting p.42); implementation half of Lemma 9.1.

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Definitions.hex_8c.hex_4e.Def_MetricTSPSublinear_alg91f

open scoped Classical

namespace MetricTSPSublinear

/-- **The RAM layer of Lemma 9.1** (untimed) for the algorithm with the representation-level `τ̂` phase
(`Def_MetricTSPSublinear_alg91f`, paper arXiv:2611.04283 §9.2.2). For every rational accuracy `0 < ε ≤ 10⁻⁷` and
every rational exponent `0 < a ≤ amax ε`, the algorithm of §9 with the standard parameters `Par.std ε a` is
realized by an admissible distance-oracle RAM program (`MTSPS9F.RamInterface ε a`).

**Formalization Note.** Replaces `lemma_9_1_ramE`, whose interface (`MTSPS9E.Impl.Lawful2.pot_real` together with
`pot_sup`, i.e. `pot = N_cg`, and the `X'` test against the segment set `X`) is not implementable within the
query budget: the program sees only representations of segments (§9.2.2). The `F` variant tests against the
representation set `X̃`, replaces those laws by the representation law `PotRep`, and draws `Tp·⌈n^{a0/10}⌉`
peeling samples. -/
theorem lemma_9_1_ramF : ∀ ε a : ℚ, 0 < ε → ε ≤ 1 / 10 ^ 7 → 0 < a → (a : ℝ) ≤ MTSPS9E.amax (ε : ℝ) →
    MTSPS9F.RamInterface (ε : ℝ) (a : ℝ) := by sorry

end MetricTSPSublinear
