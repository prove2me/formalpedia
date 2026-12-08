-- Prove2me | Theorems.hex_6d.hex_0f.Thm_QDriftConc_proposition_3_2
-- name    : QDriftConc.proposition_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.219369+00:00
-- url     : https://prove2.me/theorems/6d0fbb88-597a-5d1e-9870-a812c8360cba
-- title:
--   Proposition 3.2 — qDRIFT bias $\|e^{-itH}-\mathbb E[V_N\cdots V_1]\|\le t^2\lambda^2/N$
-- statement:
--   Let $H=\sum_{j=1}^Lh_j$ with Hermitian terms on $\mathbb C^d$, $\lambda=\sum_j\|h_j\|>0$, $t\in\mathbb R$, $N\ge1$, and let $V_N\cdots V_1$ be the i.i.d. qDRIFT product (Eq. (4)). Then
--   $$\big\|e^{-itH}-\mathbb E[V_N\cdots V_1]\big\|\le\frac{t^2\lambda^2}{N}.$$
--   Here $\mathbb E[V_N\cdots V_1]=\sum_{\omega}\big(\prod_kp_{\omega_k}\big)V_{\omega_N}\cdots V_{\omega_1}$ over runs $\omega\in\{1,\dots,L\}^N$.
--
--   Differences from the source:
--   - generalization: evolution time t > 0 → every real t; reason: the bound is even in t; t > 0 is the special case
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: number of steps N (t/N in Eq. (4)) → N ≥ 1; reason: t/N is undefined at N = 0
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.2 (p. 17)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.2** (p. 17). For the i.i.d. qDRIFT product with `N ≥ 1` steps,
`‖exp(−itH) − E[V_N ⋯ V_1]‖ ≤ t²λ²/N`. -/
theorem proposition_3_2 {d L : ℕ} (h : Fin L → Op d) (hH : ∀ j, (h j).IsHermitian)
    (hlam : 0 < lam h) (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    opNorm (hamEvol (hamiltonian h) t - qdriftMean h t N) ≤ t ^ 2 * lam h ^ 2 / N := by sorry

end QDriftConc
