-- Prove2me | Theorems.hex_51.hex_a2.Thm_MeloNoisyFermion_lemma_4
-- name    : MeloNoisyFermion.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:50.626211+00:00
-- url     : https://prove2.me/theorems/51a2fc12-1e67-555e-93da-283d0b085094
-- title:
--   Lemma 4 (corrected: FLO twirl over $O(2m)$, not $SO(2m)$) — $\Pi_{\Lambda=0}=\binom{2m}m S(|0,0\rangle\langle0,0|)$; $\ker\Lambda=\mathrm{span}\{\psi\otimes\psi\}\subseteq\mathrm{Sym}^2$
-- statement:
--   Let $\mu$ be the Haar probability measure on the real orthogonal group $O(2m)$, and let $S(|0,0\rangle\langle0,0|)=\int_{O(2m)}\sigma_R\otimes\sigma_R\,d\mu(R)$ be the twirl of the two-copy vacuum, where $\sigma_R=2^{-m}\prod_k(I+i\tilde c_{2k-1}\tilde c_{2k})$, $\tilde c=R^Tc$ (the vacuum rotated by $R$). Then:
--   1. $\binom{2m}{m}S(|0,0\rangle\langle0,0|)$ is the orthogonal projector onto the null space of $\Lambda=\sum_ic_i\otimes c_i$ (it is Hermitian, idempotent, and its range is $\ker\Lambda$);
--   2. $\ker\Lambda$ is spanned by the vectors $\psi\otimes\psi$, $\psi$ a unit vector with $|\psi\rangle\langle\psi|$ a pure Gaussian state;
--   3. $\ker\Lambda$ is contained in the symmetric subspace: $Pv=v$ for every $v\in\ker\Lambda$, $P$ the SWAP.
--
--   Differences from the source:
--   - correction: S(ϱ) = (1/Vol(U)) ∫_FLO dU U⊗U ϱ U†⊗U†, FLO unitaries U with R ∈ SO(2m) (Eq. (5), p. 4), while the measure is "the Haar measure over the real orthogonal matrices R induced by U" (p. 17) → the twirl averages σ_R ⊗ σ_R over the Haar probability measure on the full group O(2m), reflections included; reason: with SO(2m) only (parity-preserving), clause 1 is false: for m = 1, ker Λ = span{|00⟩, |11⟩} but the SO(2) twirl of |00⟩⟨00| is |00⟩⟨00| itself, so 2·S(|00⟩⟨00|) ≠ Π_{Λ=0}; a 20000-sample Monte Carlo at m = 2 gives maximal entry error 1.02 for SO(4) against 0.012 for O(4) (planning check). The page's "real orthogonal matrices R" and the paper's own vacuum of unspecified parity support the O(2m) reading; clauses 2 and 3 are unaffected
--   - encoding: the projector Π_{Λ=0} onto the null space of Λ → T = C(2m, m) • S(|0,0⟩⟨0,0|) is Hermitian, T * T = T, and range T = ker Λ; reason: these three properties characterize the orthogonal projector onto ker Λ
--   - encoding: Haar measure dU, normalized so that S is trace-preserving → IsHaarOrth μ: a probability measure on real 2m × 2m arrays, concentrated on O(2m) and invariant under left multiplication by O(2m); the integral is entrywise; reason: the normalized Haar measure of the compact group O(2m) is the unique such measure
--   - encoding: |0⟩, a Gaussian vacuum with respect to some annihilation operators, twirled by U ⊗ U → σ_R = gaussState R (1, …, 1), the vacuum of the pairs (c_{2k−1}, c_{2k}) rotated by R (U_R|0⟩⟨0|U_R†); reason: the twirl is independent of which pure Gaussian vacuum is chosen
--   - reading: "the states |ψ, ψ⟩ where ψ is a pure fermionic Gaussian state" → vectors ψ ⊗ ψ with ψ a unit vector whose projector is a pure Gaussian state (either parity); reason: a pure Gaussian state is |ψ⟩⟨ψ| for a unit vector ψ, determined up to phase, which does not change the span
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Lemma 4, p. 17

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Lemma 4** (arXiv:1208.5334v3, p. 17), with the twirl over the full orthogonal group
`O(2m)`: (a) `C(2m, m) · S(|0,0⟩⟨0,0|)` is the orthogonal projector onto `ker Λ` (Hermitian,
idempotent, with range `ker Λ`); (b) `ker Λ` is spanned by the vectors `ψ ⊗ ψ`, `ψ` a pure Gaussian
state vector; (c) `ker Λ` lies in the symmetric subspace. -/
theorem lemma_4 (m : ℕ) (μ : MeasureTheory.Measure (Fin (2 * m) → Fin (2 * m) → ℝ))
    (hμ : IsHaarOrth μ) :
    (let T := ((Nat.choose (2 * m) m : ℕ) : ℂ) • vacTwirl μ
     T.IsHermitian ∧ T * T = T ∧
       LinearMap.range (Matrix.toLin' T) = LinearMap.ker (Matrix.toLin' (Lambda m))) ∧
      LinearMap.ker (Matrix.toLin' (Lambda m)) =
        Submodule.span ℂ {v | ∃ ψ : Qubits m → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
          IsPureGaussian (vecMulVec ψ (star ψ)) ∧ v = fun xy => ψ xy.1 * ψ xy.2} ∧
      ∀ v ∈ LinearMap.ker (Matrix.toLin' (Lambda m)), Matrix.toLin' (swapOp m) v = v := by sorry

end MeloNoisyFermion
