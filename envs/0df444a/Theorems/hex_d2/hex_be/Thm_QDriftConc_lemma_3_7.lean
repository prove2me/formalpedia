-- Prove2me | Theorems.hex_d2.hex_be.Thm_QDriftConc_lemma_3_7
-- name    : QDriftConc.lemma_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:13.515455+00:00
-- url     : https://prove2.me/theorems/d2be0042-fd6d-58ce-b90a-c38955f2ae48
-- title:
--   Lemma 3.7 — $L_q$ moments of the qDRIFT fluctuation on a fixed vector
-- statement:
--   Let $H=\sum_{j=1}^Lh_j$ with Hermitian terms on $\mathbb C^d$, $\lambda>0$, $t\in\mathbb R$, $N\ge1$, $V_N,\dots,V_1$ i.i.d. qDRIFT steps and $\psi$ a unit vector. For every real $q\ge2$
--   $$\Big(\mathbb E\big\|(V_N\cdots V_1-\mathbb E[V_N\cdots V_1])\psi\big\|_{\ell_2}^q\Big)^{1/q}\le2\sqrt{\frac{(q-1)(t\lambda)^2}{N}}.$$
--
--   Differences from the source:
--   - generalization: parameters t (> 0) and λ → every real t; reason: the bound depends on t only through (tλ)²
--   - reading: |ψ⟩ → a fixed unit vector ψ; reason: the proof uses ‖ψ_k‖ = 1
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: number of steps N (t/N in Eq. (4)) → N ≥ 1; reason: t/N is undefined at N = 0
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Lemma 3.7 (p. 22)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Lemma 3.7** (p. 22). For `N ≥ 1` i.i.d. qDRIFT steps with parameters `t` and `λ > 0`,
every unit vector `ψ` and every real `q ≥ 2`,
`(E‖(V_N ⋯ V_1 − E[V_N ⋯ V_1])|ψ⟩‖^q)^{1/q} ≤ 2 √((q − 1)(tλ)²/N)`. -/
theorem lemma_3_7 {d L : ℕ} (h : Fin L → Op d) (hH : ∀ j, (h j).IsHermitian)
    (hlam : 0 < lam h) (t : ℝ) (N : ℕ) (hN : 1 ≤ N) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ)
    (q : ℝ) (hq : 2 ≤ q) :
    (qdriftExp h N fun ω => vnorm ((qdriftProduct h t N ω - qdriftMean h t N) *ᵥ ψ) ^ q) ^ (1 / q)
      ≤ 2 * Real.sqrt ((q - 1) * (t * lam h) ^ 2 / N) := by sorry

end QDriftConc
