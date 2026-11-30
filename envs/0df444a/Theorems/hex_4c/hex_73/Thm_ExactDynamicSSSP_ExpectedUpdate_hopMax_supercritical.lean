-- Prove2me | Theorems.hex_4c.hex_73.Thm_ExactDynamicSSSP_ExpectedUpdate_hopMax_supercritical
-- name    : ExactDynamicSSSP.ExpectedUpdate.hopMax_supercritical
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:30:48.144943+00:00
-- url     : https://prove2.me/theorems/4c73840e-c883-54c1-813d-f12bb78c73ee
-- title:
--   Supercritical maximum hop count $\mathbb E_jH_*=O((j/n)\log n)$
-- statement:
--   Let $H_*=\max_xH_x$ be the largest hop count of the certified shortest-path tree from $s$, under $\mathcal G_{n,j}$ with independent $U[0,C)$ weights.
--
--   **Claim.** For fixed $C,\varepsilon,K>0$ there are $K'>0$ and $n_0$ such that for all $n\ge n_0$, all $s$ and all $j$ with $(1+\varepsilon)n\le j\le\min(N,\,Kn\log n)$,
--
--   $$\mathbb E_jH_*\le K'\,\frac jn\,\log n.$$
--
--   In the paper this follows from the supercritical short-path estimate (Lemma 6.8) together with the path-weight tail (11). With Lemma 6.3 (8) it yields $\mathbb ET=O(\log^2n)$ in this range (Theorem 6.4).
-- source:
--   Liang–Chen–Zhang, STOC 2027 submission #223, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/223.pdf, proof of Theorem 6.4, p. 12 ("$\mathbb E_jH_*=O_{\varepsilon,K}(\beta\log n)$")

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate

/-- Supercritical maximum hop count: for fixed `ε, K > 0` and `(1 + ε) n ≤ j ≤ K n log n`,
`𝔼_j H_* = O_{ε,K}((j/n) log n)`. -/
theorem hopMax_supercritical (C : ℝ) (hC : 0 < C) (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K) :
    ∃ K' : ℝ, 0 < K' ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      (1 + ε) * n ≤ (j : ℝ) → (j : ℝ) ≤ K * n * Real.log n → j ≤ numPairs n →
        ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j) ≤ ENNReal.ofReal (K' * (j / n) * Real.log n) := by sorry

end ExactDynamicSSSP.ExpectedUpdate
