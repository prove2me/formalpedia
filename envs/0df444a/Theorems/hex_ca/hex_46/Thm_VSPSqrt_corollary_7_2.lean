-- Prove2me | Theorems.hex_ca.hex_46.Thm_VSPSqrt_corollary_7_2
-- name    : VSPSqrt.corollary_7_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:43:54.499423+00:00
-- url     : https://prove2.me/theorems/ca46dc6e-90f3-5590-9096-a3984d44fbe8
-- title:
--   Corollary 7.2 — partition norms of Wick tensors
-- statement:
--   Under the setting of Proposition 7.1, for every $r\ge1$ and every partition $J$ of $[r]$ with $l$ blocks,
--   $$\|M_r(\varphi)\|_J\le R^r\,r^{l/2}\,\Sigma_r^{(r-l)/2},\qquad \Sigma_r:=\sigma+2r^2+r .$$
--
--   Here $M_r(\varphi)=\mathbb E(Y+iZ)^{\otimes r}$ is the Wick tensor of the bulk.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 7, Corollary 7.2, p. 22

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem corollary_7_2 (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ) (r : ℕ) (hr : 1 ≤ r)
    (J : Finpartition (Finset.univ : Finset (Fin r))) :
    partNorm (wick N r φ : Tensor ℂ r (fun _ => N)) J.parts ≤
      Rconst ^ r * (r : ℝ) ^ ((J.parts.card : ℝ) / 2) *
        (σ + 2 * (r : ℝ) ^ 2 + r) ^ (((r : ℝ) - J.parts.card) / 2) := by sorry
end VSPSqrt
