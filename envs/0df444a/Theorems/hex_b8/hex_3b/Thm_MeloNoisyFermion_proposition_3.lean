-- Prove2me | Theorems.hex_b8.hex_3b.Thm_MeloNoisyFermion_proposition_3
-- name    : MeloNoisyFermion.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:04.078868+00:00
-- url     : https://prove2.me/theorems/b83b8e57-6fcd-545a-bc00-9fec92d8a0fb
-- title:
--   Proposition 3 — $|\langle\psi_g|a_8\rangle|^2\le\frac12$ for every pure Gaussian state $\psi_g$
-- statement:
--   For every pure Gaussian state $\sigma=|\psi_g\rangle\langle\psi_g|$ of four modes, $|\langle\psi_g|a_8\rangle|^2=\operatorname{Tr}(\sigma\,|a_8\rangle\langle a_8|)\le\frac12$.
--
--   Differences from the source:
--   - encoding: |⟨ψg|a8⟩|² for Gaussian pure states |ψg⟩ → Re Tr(σ · a8proj) for pure Gaussian σ, with a8proj the operator of Eq. (22); reason: for σ = |ψg⟩⟨ψg| and a8proj = |a8⟩⟨a8| the trace equals |⟨ψg|a8⟩|², a real number
--   - reading: Gaussian states K exp(−i Σ β_ij c_i c_j), re-expressed in the standard form (4) with λ_j ∈ [−1, 1] (pp. 3–4) → IsGaussian: gaussState R λ = 2^{−m} ∏_k (I + i λ_k c̃_{2k−1} c̃_{2k}), c̃ = Rᵀc, R ∈ SO(2m), λ ∈ [−1, 1]^m (closed); IsPureGaussian: the same with λ ∈ {−1, 1}^m (both parities); reason: the exponential form gives only full-rank states, while the paper uses the standard form with λ_j = ±1 for its pure Gaussian states throughout (p. 4, Lemma 1, Definition 1); with λ_k of either sign, SO(2m) and O(2m) give the same set
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Proposition 3, p. 13

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_82.hex_3a.Def_MeloNoisyFermion_A8

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Proposition 3** (arXiv:1208.5334v3, p. 13): for every pure Gaussian state
`σ = |ψ_g⟩⟨ψ_g|` of four modes, `|⟨ψ_g|a8⟩|² = Tr(σ |a8⟩⟨a8|) ≤ 1/2`. -/
theorem proposition_3 (σ : Op 4) (hσ : IsPureGaussian σ) :
    ((σ * a8proj).trace).re ≤ 1 / 2 := by sorry

end MeloNoisyFermion
