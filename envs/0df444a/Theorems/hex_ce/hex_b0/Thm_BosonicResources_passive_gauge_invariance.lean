-- Prove2me | Theorems.hex_ce.hex_b0.Thm_BosonicResources_passive_gauge_invariance
-- name    : BosonicResources.passive_gauge_invariance
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T07:41:48.316947+00:00
-- url     : https://prove2.me/theorems/ceb06235-6fb7-5236-8afc-2c24e39520df
-- title:
--   Passive Gaussian states have zero mean and a covariance matrix that commutes with the symplectic form
-- statement:
--   Let $\rho$ be an $n$-mode *passive* Gaussian state: a Gaussian state whose density matrix in the Fock basis is block diagonal in the total photon number, $\langle u|\rho|v\rangle=0$ whenever $|u|=\sum_i u_i\neq|v|$. Let $\mu\in\mathbb R^{2n}$ be its mean and $\Sigma$ its covariance matrix, in the ordering $(q_1,\dots,q_n,p_1,\dots,p_n)$ of the quadratures, and write $\Sigma$ in $n\times n$ blocks,
--
--   $$
--   \Sigma=\begin{pmatrix}\Sigma_{qq}&\Sigma_{qp}\\ \Sigma_{pq}&\Sigma_{pp}\end{pmatrix}.
--   $$
--
--   Then
--
--   1. $\mu=0$;
--   2. $\Sigma_{qq}=\Sigma_{pp}$ and $\Sigma_{qp}=-\Sigma_{pq}$.
--
--   In other words
--
--   $$
--   \mu=0,\qquad \Sigma=\begin{pmatrix}A&-B\\ B&A\end{pmatrix},
--   $$
--
--   and, since $\Sigma$ is symmetric, $A$ is symmetric and $B$ is antisymmetric: $\Sigma$ commutes with the symplectic form $\Omega$ and is the real form of the Hermitian matrix $A+iB$.
--
--   The statement connects the two descriptions of passive Gaussian states used in the literature. The source paper defines a passive Gaussian state as a zero-mean Gaussian state whose covariance matrix has a Williamson decomposition $\Sigma=KDK^{T}$ with $K$ symplectic and orthogonal; such a $\Sigma$ commutes with $\Omega$. Here both properties are derived from block diagonality in the photon number. Clause 1 is what allows a lower bound proved for passive states to be used for the class of zero-mean Gaussian states.
--
--   **Formalization Note** Passivity is the published predicate `BosonicLearn.IsPassive`, and "Gaussian with mean $\mu$ and covariance $\Sigma$" is `BosonicLearn.IsGaussianState`. Clause 2 is stated entrywise, $\Sigma_{q_jq_k}=\Sigma_{p_jp_k}$ and $\Sigma_{q_jp_k}=-\Sigma_{p_jq_k}$ for all modes $j,k$.
-- source:
--   Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, What resources are needed for optimal learning of bosonic Gaussian states?, https://arxiv.org/abs/2603.18136, App. A (definition of passive Gaussian states: zero mean and Williamson form V = K D K^T with K symplectic orthogonal); App. D.2, Eq. (S131)

import Mathlib
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

namespace BosonicResources

/-- **Passive Gaussian states have zero mean and a gauge-invariant covariance matrix.**
Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, *What resources are needed for optimal learning of bosonic
Gaussian states?*, arXiv:2603.18136, App. A: "A Gaussian state is called passive if it has zero mean and its covariance
matrix can be written in Williamson form as V = K D Kᵀ, where K is symplectic orthogonal"; App. D.2, Eq. (S131): "a
passive Gaussian state is a Gaussian state with a vanishing first moment and a covariance matrix Σ that admits a
Williamson decomposition Σ = O D Oᵀ via a symplectic matrix O that is also orthogonal".

Let `ρ` be a passive Gaussian state in the sense of the published `BosonicLearn.IsPassive` (a Gaussian state whose
Fock matrix is block diagonal in the total photon number), with mean `µ` and covariance matrix `Σ`, in the grouped
order `(q₁,…,qₙ,p₁,…,pₙ)`. Then
1. `µ = 0`;
2. `Σ` commutes with the symplectic form: its blocks satisfy `Σ_{qq} = Σ_{pp}` and `Σ_{qp} = −Σ_{pq}`, i.e.
   `Σ = [[A, −B], [B, A]]` with `A` symmetric and `B` antisymmetric.

**Formalization Note.** A covariance matrix `K D Kᵀ` with `K` orthogonal symplectic and `D = diag(d, d)` commutes with
`Ω`, which is clause 2; clause 1 is the "zero mean" of the paper's definition. Both follow from the invariance of a
block-diagonal state under the phase rotation `e^{iθ n̂}`. -/
theorem passive_gauge_invariance {n : ℕ} (ρ : State (Occupation (Fin n))) (hρ : IsPassive ρ)
    (μ : Fin n ⊕ Fin n → ℝ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hG : IsGaussianState ρ μ S) :
    μ = 0 ∧
      (∀ j k : Fin n, S (Sum.inl j) (Sum.inl k) = S (Sum.inr j) (Sum.inr k)) ∧
      (∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) := by sorry

end BosonicResources
