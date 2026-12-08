-- Prove2me | Theorems.hex_89.hex_18.Thm_MeloNoisyFermion_corollary_1
-- name    : MeloNoisyFermion.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:35.392121+00:00
-- url     : https://prove2.me/theorems/8918dc77-b430-5d07-aa50-779fa387e3c2
-- title:
--   Corollary 1 — for an even state, $\Lambda(\varrho\otimes\varrho)=0$ iff $\varrho$ is pure Gaussian
-- statement:
--   For an even state $\varrho$ of $m$ modes, $\Lambda(\varrho\otimes\varrho)=0$ (operator product) if and only if $\varrho$ is a pure Gaussian state.
--
--   Differences from the source:
--   - reading: Gaussian states K exp(−i Σ β_ij c_i c_j), re-expressed in the standard form (4) with λ_j ∈ [−1, 1] (pp. 3–4) → IsGaussian: gaussState R λ = 2^{−m} ∏_k (I + i λ_k c̃_{2k−1} c̃_{2k}), c̃ = Rᵀc, R ∈ SO(2m), λ ∈ [−1, 1]^m (closed); IsPureGaussian: the same with λ ∈ {−1, 1}^m (both parities); reason: the exponential form gives only full-rank states, while the paper uses the standard form with λ_j = ±1 for its pure Gaussian states throughout (p. 4, Lemma 1, Definition 1); with λ_k of either sign, SO(2m) and O(2m) give the same set
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: even operator: a linear combination of products of an even number of Majorana operators (Eq. (1), p. 3) → IsEvenOp X: X commutes with C_all = i^m c_1 ⋯ c_2m; IsEvenState = density matrix (PSD, trace 1) that is even; reason: on the full operator algebra of ℂ^{2^m} the two notions coincide (the paper notes that even operators commute with C_all, p. 3, and odd monomials anticommute with it)
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Corollary 1, p. 8

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Corollary 1** (arXiv:1208.5334v3, p. 8): for an even state `ρ`, `Λ(ρ ⊗ ρ) = 0` iff `ρ` is
a pure Gaussian state. -/
theorem corollary_1 {m : ℕ} (ρ : Op m) (hρ : IsEvenState ρ) :
    Lambda m * (ρ ⊗ₖ ρ) = 0 ↔ IsPureGaussian ρ := by sorry

end MeloNoisyFermion
