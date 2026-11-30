-- Prove2me | Theorems.hex_6c.hex_d7.Thm_MetricTSPSublinear_alg91f_xp_num
-- name    : MetricTSPSublinear.alg91f_xp_num
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:52.472705+00:00
-- url     : https://prove2.me/theorems/6cd7b32c-64d6-53f2-ad26-fa9b5b356c61
-- title:
--   Lemma 9.1 analysis: parameter arithmetic for the discarded-segment bound (representation level)
-- statement:
--   This is the parameter arithmetic behind the bound on discarded segments (Claim 9.8 of the source) for the representation-level $\widehat\tau$ estimator of Lemma 9.1.
--
--   Let $0<\varepsilon\le 10^{-7}$ and $0<a\le a_{\max}(\varepsilon)$, let $P=\mathrm{Par.std}(\varepsilon,a)$ be the standard parameters, and let $n\ge n_0$. Write $N=2^{m_U(n)}$ for the number of segment codes, $T=T_p(n)\cdot\lceil n^{a_0/10}\rceil$ for the number of peeling samples, and $\mathrm{thr}=\mathrm{thr}(n)$ for the discarding threshold. Then there is a degree cut-off $\Delta\in\mathbb N$ with
--   $$
--   N^{T}\cdot N\Delta\;+\;N\cdot N\,(N-(\Delta+1))^{T}\;\le\;(\mathrm{thr}+1)\cdot N^{T}\cdot 200n .
--   $$
--
--   The left side bounds $(\mathrm{thr}+1)\sum_f|X'(f)|$, summed over all $N^T$ pivot sequences $f$, by the hitting argument: a representation of degree at most $\Delta$ contributes at most $\Delta$, and one of larger degree survives all $T$ samples only for $(N-(\Delta+1))^T$ sequences. Dividing by $N^T(\mathrm{thr}+1)$ gives an expected number of discarded segments of at most $200n$, which is what the accuracy proof of $\widehat\tau$ uses.
--
--   **Formalization Note** The quantities are the definitions `Par.std`, `Par.mU`, `Par.thr` of `MetricTSPSublinear_alg91e` and `MTSPS9F.TpE` of `MetricTSPSublinear_alg91f`; the inequality is stated over $\mathbb R$ with natural-number casts.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §9.2.2, Claim 9.8 (hitting argument), pp.39–41.

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Definitions.hex_8c.hex_4e.Def_MetricTSPSublinear_alg91f

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9E in
/-- **Parameter arithmetic for the `X'` bound** of the representation-level `τ̂` estimator
(`Def_MetricTSPSublinear_alg91f`, paper arXiv:2611.04283 §9.2.2, Claim 9.8): for the standard parameters
`Par.std ε a` (`0 < ε ≤ 10⁻⁷`, `0 < a ≤ amax ε`, `n ≥ n0`), with `N = 2^{mU}` codes, `T = TpE` peeling samples and
threshold `thr`, some degree cut-off `Δ` satisfies `N^T·N·Δ + N·N·(N − (Δ+1))^T ≤ (thr + 1)·N^T·200n`
(the right side of the hitting bound `(thr+1)·Σ_f |X'(f)| ≤ N^T·N·Δ + N·N·(N−(Δ+1))^T` becomes `N^T·εU*`). -/
theorem alg91f_xp_num {n : ℕ} {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : ∃ Δ : ℕ,
    ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (MTSPS9F.TpE (Par.std ε a) n) * ((2 ^ (Par.std ε a).mU n : ℕ) * Δ) +
      ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) * ((2 ^ (Par.std ε a).mU n : ℕ) *
        (((2 ^ (Par.std ε a).mU n - (Δ + 1) : ℕ) : ℝ)) ^ (MTSPS9F.TpE (Par.std ε a) n)) ≤
      (((Par.std ε a).thr n : ℝ) + 1) *
        (((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (MTSPS9F.TpE (Par.std ε a) n) * (200 * n)) := by sorry

end MetricTSPSublinear
