-- Prove2me | Theorems.hex_75.hex_d3.Thm_XYSort_gaps
-- name    : XYSort.gaps
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:39:56.012902+00:00
-- url     : https://prove2.me/theorems/75d3d8ed-d33a-59e5-b8b8-18519ad03ef6
-- title:
--   Claim 5.1 — Representative approximation
-- statement:
--   For gaps in $[\mu,2\mu)$, $a$ rounds with at most $\min(m,2^k)$ representatives each give error between zero and $\mu/n^5$ when $2^{ka}\ge n^5$. This states the approximation guarantee only.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Definitions.hex_de.hex_53.Def_XYGaps

namespace XYSort

theorem gaps {m n k a : ℕ} (hn : 0 < n) (ha : 0 < a) (hk : n^5 ≤ (2^k)^a)
    (μ : ℝ) (hμ : 0 < μ) (d : Fin m → ℝ) (hd : ∀ i, μ ≤ d i ∧ d i < 2 * μ) :
    ∃ rep : ℕ → Fin m → Fin m,
      (∀ t < a, (Finset.univ.image (rep t)).card ≤ min m (2^k)) ∧
      ∀ i, 0 ≤ d i - ∑ t ∈ Finset.range a, residual d rep t (rep t i) ∧
        d i - ∑ t ∈ Finset.range a, residual d rep t (rep t i) ≤ μ / (n : ℝ)^5 := by sorry

end XYSort
