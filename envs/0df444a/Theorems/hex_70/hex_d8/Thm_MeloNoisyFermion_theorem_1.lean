-- Prove2me | Theorems.hex_70.hex_d8.Thm_MeloNoisyFermion_theorem_1
-- name    : MeloNoisyFermion.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:55.060961+00:00
-- url     : https://prove2.me/theorems/70d84aa2-66e2-573e-b7dc-baf3417a2545
-- title:
--   Theorem 1 — every even state mixed with enough white noise is convex-Gaussian
-- statement:
--   For every even state $\varrho$ of $m$ modes there is $\epsilon>0$ such that $\varrho_t=t\varrho+(1-t)I/2^m$ is convex-Gaussian for every $t\in(0,\epsilon]$; in particular $\varrho_\epsilon=\epsilon\varrho+(1-\epsilon)I/2^m$ is convex-Gaussian.
--
--   Differences from the source:
--   - generalization: there exists a sufficiently small ε > 0 such that ϱ_ε = εϱ + (1 − ε)I/2^m is convex-Gaussian → ∃ ε > 0, ∀ t ∈ (0, ε], ϱ_t is convex-Gaussian; reason: renders "sufficiently small"; specializes to the printed claim at t = ε
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: even operator: a linear combination of products of an even number of Majorana operators (Eq. (1), p. 3) → IsEvenOp X: X commutes with C_all = i^m c_1 ⋯ c_2m; IsEvenState = density matrix (PSD, trace 1) that is even; reason: on the full operator algebra of ℂ^{2^m} the two notions coincide (the paper notes that even operators commute with C_all, p. 3, and odd monomials anticommute with it)
--   - encoding: convex combinations Σ_i p_i σ_i of pure Gaussian states (Definition 1, p. 5) → finite convex combinations: ∃ k, ∃ w : Fin k → ℝ, σ : Fin k → Op m with w ≥ 0, Σ w = 1, σ_j pure Gaussian, ρ = Σ w_j σ_j; reason: Definition 1 is a finite sum Σ_i p_i σ_i; Remark 1 bounds the number of terms by 2^{2m}
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Theorem 1, p. 6

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- **Theorem 1** (arXiv:1208.5334v3, p. 6): for every even state `ρ` there is `ε > 0` such that
`ρ_t = t ρ + (1 − t) I/2^m` is convex-Gaussian for every `t ∈ (0, ε]` (in particular for `t = ε`). -/
theorem theorem_1 {m : ℕ} (ρ : Op m) (hρ : IsEvenState ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioc (0 : ℝ) ε,
      IsConvexGaussian (((t : ℝ) : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • (((2 : ℂ) ^ m)⁻¹ • (1 : Op m))) := by sorry

end MeloNoisyFermion
