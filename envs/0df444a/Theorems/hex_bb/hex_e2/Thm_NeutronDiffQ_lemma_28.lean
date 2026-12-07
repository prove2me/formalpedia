-- Prove2me | Theorems.hex_bb.hex_e2.Thm_NeutronDiffQ_lemma_28
-- name    : NeutronDiffQ.lemma_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:10.762886+00:00
-- url     : https://prove2.me/theorems/bbe2b137-692a-558a-a32f-f02ad5efd47d
-- title:
--   Lemma 28 — the minimum eigenvalue of Problem 2 is simple with an a.e. positive eigenfunction
-- statement:
--   For the data of Problem 1, assume the minimum eigenvalue $\lambda$ of Problem 2 exists. Then
--   1. there is an eigenfunction $\phi$ for $\lambda$ with $\phi>0$ almost everywhere in $\Omega$;
--   2. $\lambda$ is simple: any two eigenfunctions for $\lambda$ are proportional (a.e. on $\Omega$).
--
--   The positive principal eigenfunction is the object whose overlap with the uniform state is computed in Theorem 14.
--
--   Differences from the source:
--   - reading: λ is simple → every two λ-eigenfunctions are proportional a.e. (the eigenspace is one-dimensional); reason: for the symmetric problem the algebraic and geometric multiplicities agree; the proof shows the eigenspace is one-dimensional
--   - reading: Problem 2: (λ, ϕ) is an eigenpair if ϕ ∈ H¹₀(Ω) and a(ϕ, ψ) = λ b(ϕ, ψ) for all ψ ∈ H¹₀(Ω) → ϕ ∈ H¹₀(Ω), ϕ not a.e. zero on Ω, and the same identity (IsWeakEigenpair); reason: with ϕ = 0 every λ would satisfy (11) and λmin would not exist; Problem 1 asks for a nonzero ϕ
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 28, p. 48

import Mathlib
import Definitions.hex_d5.hex_fe.Def_NeutronDiffQ_Data

open MeasureTheory

namespace NeutronDiffQ

/-- **Lemma 28** (arXiv:2604.05098v2, p. 48). Assuming the minimum eigenvalue `λ` of Problem 2
exists, it is simple (every two eigenfunctions are proportional, i.e. the eigenspace is
one-dimensional), and the corresponding eigenfunction can be chosen to be positive almost
everywhere in `Ω`. -/
theorem lemma_28 (data : NeutronData) (lam : ℝ) (hmin : IsLeast (weakEigenvalues data) lam) :
    (∃ ϕ, IsWeakEigenpair data lam ϕ ∧ ∀ᵐ x ∂(volume.restrict Omega), 0 < ϕ x) ∧
    ∀ ϕ ψ, IsWeakEigenpair data lam ϕ → IsWeakEigenpair data lam ψ →
      ∃ c : ℝ, ψ =ᵐ[volume.restrict Omega] c • ϕ := by sorry

end NeutronDiffQ
