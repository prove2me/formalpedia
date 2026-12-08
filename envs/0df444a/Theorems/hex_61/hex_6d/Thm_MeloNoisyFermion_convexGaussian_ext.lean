-- Prove2me | Theorems.hex_61.hex_6d.Thm_MeloNoisyFermion_convexGaussian_ext
-- name    : MeloNoisyFermion.convexGaussian_ext
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:03.458313+00:00
-- url     : https://prove2.me/theorems/616d3052-88bd-5cc9-8433-0c3f3bb66597
-- title:
--   Convex-Gaussian states have $n$-Gaussian-symmetric extensions $\sum_ip_i\sigma_i^{\otimes n}$ for all $n\ge2$ (corrected: $\mathrm{Tr}_{2,\dots,n-1}\to\mathrm{Tr}_{2,\dots,n}$) (p. 9)
-- statement:
--   Let $\varrho$ be convex-Gaussian. Then $\varrho$ has an $n$-Gaussian-symmetric extension for every $n\ge2$. More precisely, for every decomposition $\varrho=\sum_jw_j\sigma_j$ into pure Gaussian states ($w_j\ge0$, $\sum_jw_j=1$) and every $n\ge2$, $\varrho_{\rm ext}=\sum_jw_j\sigma_j^{\otimes n}$ is feasible for Program 1: $\operatorname{Tr}_{2,\dots,n}\varrho_{\rm ext}=\varrho$, $\operatorname{Tr}\varrho_{\rm ext}=1$, $\Lambda_{k,l}\varrho_{\rm ext}=0$ for all $k\ne l$, and $\varrho_{\rm ext}\ge0$.
--
--   Differences from the source:
--   - correction: "Tr2,...,n−1 ϱext = ϱ" (p. 9) → Tr_{2,…,n} ϱext = ϱ (ptraceKeep 0); reason: typo: Program 1 on the same page reads Tr_{2,…,n} ϱext = ϱ; tracing out only factors 2, …, n−1 would leave an operator on two factors, which cannot equal ϱ
--   - reading: "for all n" → every n ≥ 2; reason: Program 1 takes an integer n ≥ 2 (p. 9)
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Convex-Gaussian states have n-Gaussian-symmetric extensions for all n (p. 9), p. 9

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, p. 9: every convex-Gaussian state `ρ = Σ_i p_i σ_i` has an
`n`-Gaussian-symmetric extension for every `n ≥ 2`, namely `ρ_ext = Σ_i p_i σ_i^{⊗n}`. -/
theorem convexGaussian_ext {m : ℕ} (ρ : Op m) (hρ : IsConvexGaussian ρ) :
    (∀ n : ℕ, 2 ≤ n → HasGaussSymmExt ρ n) ∧
      ∀ (k : ℕ) (w : Fin k → ℝ) (σ : Fin k → Op m), (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
        (∀ j, IsPureGaussian (σ j)) → ρ = ∑ j, ((w j : ℝ) : ℂ) • σ j →
        ∀ n : ℕ, 2 ≤ n → IsProgram1Feasible ρ n (∑ j, ((w j : ℝ) : ℂ) • tensorPow n (σ j)) := by sorry

end MeloNoisyFermion
