-- Prove2me | Theorems.hex_87.hex_34.Thm_RenyiGapFreeGirth_lemma_4_5
-- name    : RenyiGapFreeGirth.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:09.668761+00:00
-- url     : https://prove2.me/theorems/8734a2c3-ada2-5855-bab3-bb08f9e47089
-- title:
--   Lemma 4.5 (Support-tail bound): $H_\theta(\rho)\le\log M+2(b/M)\delta^\theta$
-- statement:
--   Let $\rho,\sigma\in M_b(\mathbb C)$ be states and $1\le M<b$ an integer with $\mathrm{rank}\,\sigma\le M$ and $\frac12\|\rho-\sigma\|_1\le\delta$. Then for every $0<\theta\le1/2$, $H_\theta(\rho)\le\log M+2\frac bM\delta^\theta$ (71).
--
--   Differences from the source: none.
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 4.5, p. 18

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 4.5 (Support-tail bound)**, arXiv:2610.06533v1, p. 18.
Let `ρ, σ ∈ M_b(ℂ)` be states and `1 ≤ M < b` an integer with `rank σ ≤ M` and
`(1/2)‖ρ − σ‖₁ ≤ δ`. Then for every `0 < θ ≤ 1/2`, `H_θ(ρ) ≤ log M + 2(b/M)δ^θ` (71). -/
theorem lemma_4_5 (b M : ℕ) (ρ σ : Matrix (Fin b) (Fin b) ℂ) (hρ : IsState ρ) (hσ : IsState σ)
    (hM1 : 1 ≤ M) (hMb : M < b) (hrank : σ.rank ≤ M)
    (δ : ℝ) (hδ : traceNorm (ρ - σ) / 2 ≤ δ) (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2) :
    renyi (θ : WithTop ℝ) ρ ≤ Real.log M + 2 * ((b : ℝ) / M) * δ ^ θ := by sorry

end RenyiGapFreeGirth
