-- Prove2me | Theorems.hex_6b.hex_e2.Thm_MeloNoisyFermion_program2_necessary
-- name    : MeloNoisyFermion.program2_necessary
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:35.436093+00:00
-- url     : https://prove2.me/theorems/6be2aa27-ca62-51af-bf2b-02081c02fe77
-- title:
--   Every convex-Gaussian state is a yes-instance of Program 2 (p. 11)
-- statement:
--   Every convex-Gaussian state $\varrho$ has an extension $\varrho_{\rm ext}$ on two copies with $\operatorname{Tr}_2\varrho_{\rm ext}=\varrho$, $\operatorname{Tr}\varrho_{\rm ext}=1$, $\Lambda\varrho_{\rm ext}=0$, $\varrho_{\rm ext}\ge0$ and $\varrho_{\rm ext}^{T_1}\ge0$ (Program 2 answers yes). Equivalently, a negative answer of Program 2 certifies that $\varrho$ is not convex-Gaussian.
--
--   Differences from the source:
--   - reading: "a negative answer means that the state is not convex-Gaussian" → IsConvexGaussian ρ → ∃ ρext, IsProgram2Feasible ρ ρext; reason: the contrapositive of the printed claim
--   - encoding: T1, the transposition map on the first tensor factor → ptransposeAt 0, the transpose on the first factor in the computational (Jordan–Wigner) basis; reason: positivity of the partial transpose does not depend on the basis chosen
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Negative answer of Program 2 certifies non-convex-Gaussianity (p. 11), p. 11

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, p. 11: every convex-Gaussian state is a yes-instance of Program 2, so a
negative answer of Program 2 certifies that `ρ` is not convex-Gaussian. -/
theorem program2_necessary {m : ℕ} (ρ : Op m) (hρ : IsConvexGaussian ρ) :
    ∃ ρext, IsProgram2Feasible ρ ρext := by sorry

end MeloNoisyFermion
