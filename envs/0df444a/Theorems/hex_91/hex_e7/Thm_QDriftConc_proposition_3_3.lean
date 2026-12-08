-- Prove2me | Theorems.hex_91.hex_e7.Thm_QDriftConc_proposition_3_3
-- name    : QDriftConc.proposition_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:11.922706+00:00
-- url     : https://prove2.me/theorems/91e7cfbd-bc58-5986-87e0-983260e744dd
-- title:
--   Proposition 3.3 — qDRIFT operator-norm concentration $\Pr[\|V_N\cdots V_1-\mathbb E[V_N\cdots V_1]\|\ge\epsilon/2]\le2de^{-N\epsilon^2/(44t^2\lambda^2)}$
-- statement:
--   Let $H=\sum_{j=1}^Lh_j$ with Hermitian terms on $\mathbb C^d$, $\lambda=\sum_j\|h_j\|>0$, $t>0$, $N\ge1$, and let $V_N,\dots,V_1$ be i.i.d. qDRIFT steps (Eq. (4)). Then
--   1. $\Pr\big[\|V_N\cdots V_1-\mathbb E[V_N\cdots V_1]\|\ge\epsilon/2\big]\le2d\exp\big(-\frac{N\epsilon^2}{44t^2\lambda^2}\big)$ for every $\epsilon\in[0,4t\lambda]$;
--   2. for $\epsilon>0$ and $\delta\in(0,1)$: if $N\ge\frac{44t^2\lambda^2}{\epsilon^2}\log\frac{2d}{\delta}$ then $\|V_N\cdots V_1-\mathbb E[V_N\cdots V_1]\|\le\epsilon/2$ with probability at least $1-\delta$.
--
--   Differences from the source:
--   - generalization: clause 2 stated after the range ϵ ∈ [0, 4tλ] → every ϵ > 0; reason: for ϵ > 4tλ the deviation is ≤ 2tλ < ϵ/2 surely, so the claim extends
--   - reading: δ unconstrained → δ ∈ (0, 1); reason: a failure probability, as in the paper's 'with probability at least 1 − δ'
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: number of steps N (t/N in Eq. (4)) → N ≥ 1; reason: t/N is undefined at N = 0
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.3 (p. 19)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.3** (qDRIFT: operator norm concentration, p. 19). For `N ≥ 1` i.i.d.
qDRIFT steps on `ℂ^d` with `λ > 0` and `t > 0`:
(i) `Pr[‖V_N ⋯ V_1 − E[V_N ⋯ V_1]‖ ≥ ϵ/2] ≤ 2d exp(−Nϵ²/(44t²λ²))` for every `ϵ ∈ [0, 4tλ]`;
(ii) if `N ≥ (44t²λ²/ϵ²) log(2d/δ)` (`ϵ > 0`, `δ ∈ (0,1)`), then
`‖V_N ⋯ V_1 − E[V_N ⋯ V_1]‖ ≤ ϵ/2` with probability at least `1 − δ`. -/
theorem proposition_3_3 {d L : ℕ} (h : Fin L → Op d) (hH : ∀ j, (h j).IsHermitian)
    (hlam : 0 < lam h) (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : 1 ≤ N) :
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 4 * t * lam h →
      qdriftProb h N {ω | ε / 2 ≤ opNorm (qdriftProduct h t N ω - qdriftMean h t N)} ≤
        2 * d * Real.exp (-(N * ε ^ 2) / (44 * t ^ 2 * lam h ^ 2))) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 1 →
      44 * t ^ 2 * lam h ^ 2 / ε ^ 2 * Real.log (2 * d / δ) ≤ N →
      1 - δ ≤
        qdriftProb h N {ω | opNorm (qdriftProduct h t N ω - qdriftMean h t N) ≤ ε / 2}) := by sorry

end QDriftConc
