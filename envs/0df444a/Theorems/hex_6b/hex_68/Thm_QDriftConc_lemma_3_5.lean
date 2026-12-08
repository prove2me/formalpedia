-- Prove2me | Theorems.hex_6b.hex_68.Thm_QDriftConc_lemma_3_5
-- name    : QDriftConc.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:56.525883+00:00
-- url     : https://prove2.me/theorems/6b6883c8-7efa-5576-8ff1-c38e0608ba19
-- title:
--   Lemma 3.5 (corrected: first display restored from the proof) — one qDRIFT step: $\|V-\mathbb EV\|\le2t\lambda/N$ and $\|\mathbb EV-U^{1/N}\|\le t^2\lambda^2/N^2$
-- statement:
--   Let $H=\sum_{j=1}^Lh_j$ with Hermitian $h_j\in\mathbb C^{d\times d}$, $\lambda=\sum_j\|h_j\|>0$, $t\in\mathbb R$ and $N\ge1$. One qDRIFT step (Eq. (4)) is $V=V_j=\exp(-i\tfrac tN\tfrac{\lambda}{\|h_j\|}h_j)$ with probability $p_j=\|h_j\|/\lambda$; $\mathbb EV=\sum_jp_jV_j$ and $U^{1/N}=\exp(-i\tfrac tN H)$. Then
--   1. $\|V_j-\mathbb EV\|\le 2|t|\lambda/N$ for every $j$ with $\|h_j\|>0$ (every value $V$ takes with positive probability, i.e. almost surely);
--   2. $\|\mathbb EV-U^{1/N}\|\le t^2\lambda^2/N^2$.
--
--   Differences from the source:
--   - correction: the statement's first display is missing in the PDF ('obeys [ ] (almost surely) and …', p. 17) → ‖V − EV‖ ≤ 2|t|λ/N almost surely; reason: restored from the proof ('we conclude ‖V − (EV)‖ ≤ 2tλ/N', p. 18) and from its use in the proof of Proposition 3.3 (p. 19)
--   - generalization: evolution time t > 0 → every real t, with |t| in clause 1; reason: both bounds are even in t; t > 0 is the special case
--   - encoding: V almost surely → every gate V_j with ‖h_j‖ > 0; reason: these are exactly the values of positive probability
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: number of steps N (t/N in Eq. (4)) → N ≥ 1; reason: t/N is undefined at N = 0
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Lemma 3.5 (p. 17)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Lemma 3.5** (p. 17; first display restored from the proof, p. 18). Let `H = Σ_j h_j` with
Hermitian terms on `ℂ^d`, `λ = Σ_j ‖h_j‖ > 0`, `t` real and `N ≥ 1`, and let `V` be one qDRIFT
step (Eq. (4)), `EV = Σ_j p_j V_j`, `U^{1/N} = exp(−i (t/N) H)`. Then
(i) `‖V − EV‖ ≤ 2|t|λ/N` for every value `V = V_j` that occurs (`‖h_j‖ > 0`), i.e. almost surely;
(ii) `‖EV − U^{1/N}‖ ≤ t²λ²/N²`. -/
theorem lemma_3_5 {d L : ℕ} (h : Fin L → Op d) (hH : ∀ j, (h j).IsHermitian)
    (hlam : 0 < lam h) (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∀ j, 0 < opNorm (h j) →
      opNorm (qdriftGate h t N j - qdriftStepMean h t N) ≤ 2 * |t| * lam h / N) ∧
    opNorm (qdriftStepMean h t N - hamEvol (hamiltonian h) (t / N)) ≤
      t ^ 2 * lam h ^ 2 / (N : ℝ) ^ 2 := by sorry

end QDriftConc
