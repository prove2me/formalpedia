-- Prove2me | Theorems.hex_b9.hex_ed.Thm_MeloNoisyFermion_theorem_2
-- name    : MeloNoisyFermion.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:13.491031+00:00
-- url     : https://prove2.me/theorems/b9ed5181-3f29-53b3-9678-5ca585daa223
-- title:
--   Theorem 2 — all-$n$ Gaussian-symmetric extendibility gives a trace-norm limit of convex-Gaussian states
-- statement:
--   Let $\varrho$ be an even state of $m$ modes. If $\varrho$ has an $n$-Gaussian-symmetric extension (Program 1 is feasible for input $\varrho$ and $n$) for every $n\ge2$, then there are convex-Gaussian states $\omega_1,\omega_2,\dots$ with
--   $$\lim_{n\to\infty}\|\varrho-\omega_n\|_1=0.$$
--
--   Differences from the source:
--   - reading: "has a n-Gaussian-symmetric extension for all n" → ∀ n ≥ 2, HasGaussSymmExt ρ n; reason: Program 1 takes an integer n ≥ 2 as input (p. 9); "for all n" ranges over its inputs
--   - encoding: the sequence ω_1, ω_2, … → ω : ℕ → Op m (indexed from 0); reason: an index shift does not change the limit
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: even operator: a linear combination of products of an even number of Majorana operators (Eq. (1), p. 3) → IsEvenOp X: X commutes with C_all = i^m c_1 ⋯ c_2m; IsEvenState = density matrix (PSD, trace 1) that is even; reason: on the full operator algebra of ℂ^{2^m} the two notions coincide (the paper notes that even operators commute with C_all, p. 3, and odd monomials anticommute with it)
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Theorem 2, p. 9

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Theorem 2** (arXiv:1208.5334v3, p. 9): if an even state `ρ` has an `n`-Gaussian-symmetric
extension for every `n ≥ 2`, then there are convex-Gaussian states `ω_1, ω_2, …` with
`‖ρ − ω_n‖₁ → 0`. -/
theorem theorem_2 {m : ℕ} (ρ : Op m) (hρ : IsEvenState ρ)
    (hext : ∀ n : ℕ, 2 ≤ n → HasGaussSymmExt ρ n) :
    ∃ ω : ℕ → Op m, (∀ n, IsConvexGaussian (ω n)) ∧
      Filter.Tendsto (fun n => traceNorm (ρ - ω n)) Filter.atTop (nhds 0) := by sorry

end MeloNoisyFermion
