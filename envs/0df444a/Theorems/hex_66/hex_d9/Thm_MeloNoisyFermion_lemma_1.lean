-- Prove2me | Theorems.hex_66.hex_d9.Thm_MeloNoisyFermion_lemma_1
-- name    : MeloNoisyFermion.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:26.381641+00:00
-- url     : https://prove2.me/theorems/66d96f25-dd09-521d-963d-d5a59141116f
-- title:
--   Lemma 1 — the correlation matrix of an even state has spectrum $\pm i\lambda_k$, $|\lambda_k|\le1$; $M^TM\le I$ with equality iff pure Gaussian
-- statement:
--   Let $\varrho$ be an even density matrix of $m$ modes with correlation matrix $M$. Then:
--   1. $M=R\big(\bigoplus_{k=1}^m\begin{pmatrix}0&\lambda_k\\-\lambda_k&0\end{pmatrix}\big)R^T$ for some $R\in SO(2m)$ and $\lambda\in[-1,1]^m$; so $M$ has eigenvalues $\pm i\lambda_k$ with $\lambda_k\in[-1,1]$, $k=1,\dots,m$;
--   2. $M^TM\le I$ ($I-M^TM$ is positive semidefinite);
--   3. $M^TM=I$ if and only if $\varrho$ is a pure Gaussian state.
--
--   Differences from the source:
--   - encoding: "M has eigenvalues ±iλ_k with λ_k ∈ [−1, 1] and k ∈ {1, ..., m}" → M = R (⊕_k [[0, λ_k], [−λ_k, 0]]) Rᵀ with R ∈ SO(2m) and |λ_k| ≤ 1; reason: the real normal form (3) of the antisymmetric M, used in the proof; it determines the spectrum ±iλ_k with multiplicity
--   - encoding: MᵀM ≤ I → (1 − Mᵀ M).PosSemidef (real matrices); reason: the Loewner order on real symmetric matrices
--   - reading: Gaussian states K exp(−i Σ β_ij c_i c_j), re-expressed in the standard form (4) with λ_j ∈ [−1, 1] (pp. 3–4) → IsGaussian: gaussState R λ = 2^{−m} ∏_k (I + i λ_k c̃_{2k−1} c̃_{2k}), c̃ = Rᵀc, R ∈ SO(2m), λ ∈ [−1, 1]^m (closed); IsPureGaussian: the same with λ ∈ {−1, 1}^m (both parities); reason: the exponential form gives only full-rank states, while the paper uses the standard form with λ_j = ±1 for its pure Gaussian states throughout (p. 4, Lemma 1, Definition 1); with λ_k of either sign, SO(2m) and O(2m) give the same set
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: even operator: a linear combination of products of an even number of Majorana operators (Eq. (1), p. 3) → IsEvenOp X: X commutes with C_all = i^m c_1 ⋯ c_2m; IsEvenState = density matrix (PSD, trace 1) that is even; reason: on the full operator algebra of ℂ^{2^m} the two notions coincide (the paper notes that even operators commute with C_all, p. 3, and odd monomials anticommute with it)
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Lemma 1, p. 5

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Lemma 1** (arXiv:1208.5334v3, p. 5): the correlation matrix `M` of an even density matrix has
eigenvalues `±iλ_k` with `λ_k ∈ [−1, 1]` (it is `R (⊕_k [[0, λ_k], [−λ_k, 0]]) Rᵀ` with
`R ∈ SO(2m)`), `MᵀM ≤ I`, and `MᵀM = I` iff `ρ` is a pure Gaussian state. -/
theorem lemma_1 {m : ℕ} (ρ : Op m) (hρ : IsEvenState ρ) :
    (∃ R ∈ Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ, ∃ lam : Fin m → ℝ,
        (∀ k, |lam k| ≤ 1) ∧ corrMatrix ρ = R * blockForm lam * Rᵀ) ∧
      (1 - (corrMatrix ρ)ᵀ * corrMatrix ρ).PosSemidef ∧
      ((corrMatrix ρ)ᵀ * corrMatrix ρ = 1 ↔ IsPureGaussian ρ) := by sorry

end MeloNoisyFermion
