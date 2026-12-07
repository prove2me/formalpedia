-- Prove2me | Theorems.hex_67.hex_04.Thm_ScroogeSRQC_Main_theorem_2
-- name    : ScroogeSRQC.Main.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:43.183271+00:00
-- url     : https://prove2.me/theorems/6704bed9-176d-5cbc-835b-d4443ceb36a0
-- title:
--   Theorem 2 — moments of Scrooge output marginals $\mathbb E_{\psi\sim\mathcal S_\rho}[P^\psi_B(x_B)^k]$ within relative error $\varepsilon_{x_B}$ of $P^\rho_B(x_B)^k$
-- statement:
--   **Theorem 2 (marginals of Scrooge output distributions).** There is an absolute constant $K>0$ with the following property. Let $\rho$ be an $n$-qubit density matrix and $\psi\sim\mathcal S_\rho$ a state of the Scrooge ensemble. Let $A\subseteq[n]$, $B=[n]\setminus A$, and let $x_B\in\{0,1\}^{|B|}$ satisfy $P^\rho_B(x_B)>0$. Let $\rho_{x_B}=\langle x_B|\rho|x_B\rangle/P^\rho_B(x_B)$ be the post-measurement state on $A$. For every integer $k\ge1$ with
--   $$k\le2^{S_\infty(\rho)/3-1}\qquad\text{and}\qquad k(k-1)\le2^{S_k(\rho_{x_B})},$$
--   we have
--   $$(1-\varepsilon_{x_B})P^\rho_B(x_B)^k\le\mathbb E_{\psi\sim\mathcal S_\rho}\big[P^\psi_B(x_B)^k\big]\le(1+\varepsilon_{x_B})P^\rho_B(x_B)^k,\qquad\varepsilon_{x_B}=\frac{k(k-1)}{2^{S_k(\rho_{x_B})}}+K\frac{k^2}{2^{S_\infty(\rho)/2}}.$$
--   Here $P^\sigma_B$ is the marginal on $B$ of the computational-basis output distribution of $\sigma$, $S_k$ the $k$-th Rényi entropy and $S_\infty$ the min-entropy (base 2).
--
--   The theorem controls moments of measurement-outcome probabilities of Scrooge-random states; applied with $[n]\to A$, $A\to A_2$, $B\to A_1$ it is the step from the Scrooge Hypothesis to Lemma 1.
--
--   Differences from the source:
--   - reading: ε_{x_B} = k(k−1)/2^{S_k(ρ_{x_B})} + O(k²/2^{S∞(ρ)/2}) → the O-term is K·k²/2^{S∞(ρ)/2} for one absolute constant K > 0 fixed before the register, ρ, A, x_B and k; reason: standard meaning of an O-bound that is uniform in all parameters (the proof takes it from the Scrooge-moment approximation (A4)–(A6) of [22])
--   - encoding: n-qubit register [n] with a subregion A ⊆ [n] and B = [n] \ A → an arbitrary finite set Q of qubits, A a finite subset, B its complement; reason: relabelling of qubits; same instances
--   - encoding: S_k(ρ_{x_B}), k-th Rényi entropy → base-2 Rényi entropy, with S_1 the von Neumann entropy; reason: tr ρ^ℓ = 2^{−(ℓ−1)S_ℓ} (Eq. (A11)) fixes base 2; at k = 1 the term k(k−1)/2^{S_k} vanishes, so the value of S_1 does not matter
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix A 2, PDF p. 13, Theorem 2, Eq. (A7)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_36.hex_53.Def_ScroogeSRQC_Main_Hypothesis

noncomputable section

namespace ScroogeSRQC.Main

open Matrix MeasureTheory

/-- **Theorem 2** (arXiv:2608.12255v1, Appendix A 2, PDF p. 13; marginals of Scrooge output
distributions). There is an absolute constant `K > 0` such that the following holds. Let `ρ` be
a density matrix of the register `Q`, `A ⊆ Q`, `B = Q \ A`, and let `x_B` (the values of `x` on
`B`) satisfy `P^ρ_B(x_B) > 0`. Let `ρ_{x_B} = ⟨x_B|ρ|x_B⟩ / P^ρ_B(x_B)` be the post-measurement
state on `A`. For every `k ≥ 1` with `k ≤ 2^{S∞(ρ)/3 - 1}` and `k(k-1) ≤ 2^{S_k(ρ_{x_B})}`,
`(1 - ε) P^ρ_B(x_B)^k ≤ E_{ψ∼S_ρ}[P^ψ_B(x_B)^k] ≤ (1 + ε) P^ρ_B(x_B)^k` with
`ε = k(k-1)/2^{S_k(ρ_{x_B})} + K k²/2^{S∞(ρ)/2}` (Eq. (A7)). -/
theorem theorem_2 : ∃ K : ℝ, 0 < K ∧
    ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ),
      IsDensity ρ → ∀ (A : Finset Q) (x : Q → Bool), 0 < marg (outDist ρ) Aᶜ x →
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (2 : ℝ) ^ (minEntropy ρ / 3 - 1) →
      let PB : ℝ := marg (outDist ρ) Aᶜ x
      let ρx : Matrix (↥A → Bool) (↥A → Bool) ℂ :=
        fun a a' => ρ (glue x A a) (glue x A a') / (PB : ℂ)
      ((k : ℝ) * (k - 1) ≤ (2 : ℝ) ^ renyi k ρx) →
      let ε : ℝ := (k : ℝ) * (k - 1) / (2 : ℝ) ^ renyi k ρx +
        K * (k : ℝ) ^ 2 / (2 : ℝ) ^ (minEntropy ρ / 2)
      (1 - ε) * PB ^ k ≤ ∫ ψ, marg (vecDist (fun y => ψ y)) Aᶜ x ^ k ∂(scrooge ρ) ∧
        ∫ ψ, marg (vecDist (fun y => ψ y)) Aᶜ x ^ k ∂(scrooge ρ) ≤ (1 + ε) * PB ^ k := by sorry

end ScroogeSRQC.Main
