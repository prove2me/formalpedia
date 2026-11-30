-- Prove2me | Theorems.hex_95.hex_1c.Thm_SwitchingRegret_Dyadic_sample_spec
-- name    : SwitchingRegret.Dyadic.sample_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:20.867641+00:00
-- url     : https://prove2.me/theorems/951c0280-db2e-437a-b806-2c0c6c4f1c93
-- title:
--   Inverse-CDF sampling is measurable and has the prescribed law
-- statement:
--   Let $K\ge1$. For a vector $p\in\mathbb R^K$ and $u\in\mathbb R$ let $\mathrm{sample}(p,u)$ be the inverse-CDF sampler of Algorithm 1: the smallest arm $a$ with $u\le\sum_{k\le a}p_k$ (and arm $0$ if there is none).
--
--   1. The map $(p,u)\mapsto \mathrm{sample}(p,u)$ is measurable.
--   2. If $p$ is a probability vector and $U$ is uniform on $(0,1)$, then for every arm $i$,
--   $$\Pr\bigl(\mathrm{sample}(p,U)=i\bigr)=p_i .$$
--
--   This is the fact that "the sampled arm is distributed according to the current distribution", used for every conditional-expectation computation of the bandit estimators.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Appendix A.1, PDF p.17 (inverse-CDF sampling rule $i=\min\{a: u\le\sum_{k\le a}r_k\}$)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem sample_spec {K : ℕ} [NeZero K] :
    Measurable (fun z : Vec K × ℝ => sample z.1 z.2) ∧
      ∀ p : Vec K, simplex p → ∀ i : Fin K, uniform01 {u | sample p u = i} = ENNReal.ofReal (p i) := by sorry

end SwitchingRegret.Dyadic
