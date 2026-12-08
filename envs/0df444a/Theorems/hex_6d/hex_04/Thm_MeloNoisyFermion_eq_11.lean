-- Prove2me | Theorems.hex_6d.hex_04.Thm_MeloNoisyFermion_eq_11
-- name    : MeloNoisyFermion.eq_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:13.95202+00:00
-- url     : https://prove2.me/theorems/6d04ffba-3787-5e56-808e-a4369dd9863c
-- title:
--   Eq. (11) — $\|\Lambda(\varrho\otimes\varrho)\Lambda\|_1=\sum_{a,b}\operatorname{Tr}[(c_a\otimes c_a)(\varrho\otimes\varrho)(c_b\otimes c_b)]=2m-\operatorname{Tr}M^TM$
-- statement:
--   For every even state $\varrho$ of $m$ modes with correlation matrix $M$,
--   $$\|\Lambda(\varrho\otimes\varrho)\Lambda\|_1=\sum_{a,b=1}^{2m}\operatorname{Tr}[(c_a\otimes c_a)(\varrho\otimes\varrho)(c_b\otimes c_b)]=2m-\sum_{a\ne b}(\operatorname{Tr}ic_ac_b\varrho)^2=2m-\sum_{a,b}M_{ab}^2=2m-\operatorname{Tr}M^TM.$$
--
--   Differences from the source:
--   - encoding: the chain of equalities (11) between real numbers → four equalities in ℂ (the trace norm and the real entries M_ab cast to ℂ); reason: Tr[(c_a⊗c_a)(ϱ⊗ϱ)(c_b⊗c_b)] and Tr(i c_a c_b ϱ) are complex expressions; for Hermitian ϱ they are real and the chain is the printed one
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: even operator: a linear combination of products of an even number of Majorana operators (Eq. (1), p. 3) → IsEvenOp X: X commutes with C_all = i^m c_1 ⋯ c_2m; IsEvenState = density matrix (PSD, trace 1) that is even; reason: on the full operator algebra of ℂ^{2^m} the two notions coincide (the paper notes that even operators commute with C_all, p. 3, and odd monomials anticommute with it)
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Eq. (11), p. 8

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Eq. (11)** (arXiv:1208.5334v3, p. 8): for an even state `ρ` with correlation matrix `M`,
`‖Λ(ρ⊗ρ)Λ‖₁ = Σ_{a,b} Tr[(c_a⊗c_a)(ρ⊗ρ)(c_b⊗c_b)] = 2m − Σ_{a≠b} (Tr i c_a c_b ρ)²
= 2m − Σ_{a,b} M_ab² = 2m − Tr MᵀM`. -/
theorem eq_11 {m : ℕ} (ρ : Op m) (hρ : IsEvenState ρ) :
    ((traceNorm (Lambda m * (ρ ⊗ₖ ρ) * Lambda m) : ℝ) : ℂ) =
        ∑ a, ∑ b, ((majorana m a ⊗ₖ majorana m a) * (ρ ⊗ₖ ρ) *
          (majorana m b ⊗ₖ majorana m b)).trace ∧
      ∑ a, ∑ b, ((majorana m a ⊗ₖ majorana m a) * (ρ ⊗ₖ ρ) *
          (majorana m b ⊗ₖ majorana m b)).trace =
        (2 * m : ℂ) - ∑ a, ∑ b,
          (if a = b then 0 else (Complex.I * (majorana m a * majorana m b * ρ).trace) ^ 2) ∧
      (2 * m : ℂ) - ∑ a, ∑ b,
          (if a = b then 0 else (Complex.I * (majorana m a * majorana m b * ρ).trace) ^ 2) =
        (2 * m : ℂ) - ∑ a, ∑ b, ((corrMatrix ρ a b : ℝ) : ℂ) ^ 2 ∧
      (2 * m : ℂ) - ∑ a, ∑ b, ((corrMatrix ρ a b : ℝ) : ℂ) ^ 2 =
        (2 * m : ℂ) - (((corrMatrix ρ)ᵀ * corrMatrix ρ).trace : ℂ) := by sorry

end MeloNoisyFermion
