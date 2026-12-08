-- Prove2me | Theorems.hex_5f.hex_12.Thm_SteeringCondExp_lemma_21
-- name    : SteeringCondExp.lemma_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:19.887642+00:00
-- url     : https://prove2.me/theorems/5f12e1d4-2c7c-5164-ba63-300e4c3376dc
-- title:
--   Lemma 21 — an irreducible inclusion with a faithful conditional expectation has a state vector with $E$-invariant marginal
-- statement:
--   Let $N\subset M\subset B(H)$ be an irreducible subfactor inclusion with a normal faithful conditional expectation $E:M\to N$. Then there is a state vector $\Phi\in H$ whose marginals satisfy $\varphi_M=\varphi_N\circ E$, i.e. $\langle\Phi,x\Phi\rangle=\langle\Phi,E(x)\Phi\rangle$ for $x\in M$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: state vector Ω and ω_Ω = ⟨Ω, · Ω⟩ → vecState Ω a = ⟪Ω, a Ω⟫_ℂ with ‖Ω‖ = 1; reason: Mathlib’s inner product is conjugate linear in the first slot, as the paper’s ⟨·,·⟩
--   - encoding: factors and their inclusions act on a Hilbert space H (a factor has centre ℂ1 ≅ ℂ, so 1 ≠ 0) → [Nontrivial H]; reason: IsFactor/IsIrreducibleSubfactor as defined also hold on the zero space H = 0, where no state vector exists and the statement is false; Nontrivial H excludes only that degenerate case, which the paper's factors (nonzero by definition) never cover
-- source:
--   arXiv:2608.10783v1, Lemma 21, p. 19 (PDF page 19)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 21 (arXiv:2608.10783v1, p. 19): let `N ⊂ M` be an irreducible subfactor inclusion on `H`
with a normal faithful conditional expectation `E : M → N`. Then some state vector `Φ ∈ H` has
marginals with `φ_M = φ_N ∘ E`. -/
theorem lemma_21 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    (N M : VonNeumannAlgebra H) (hNM : IsIrreducibleSubfactor N M)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (hE : IsNormalCondExp M N E)
    (hEf : IsFaithfulOn (M : Set (H →L[ℂ] H)) E) :
    ∃ Φ : H, ‖Φ‖ = 1 ∧ ∀ x ∈ M, vecState Φ x = vecState Φ (E x) := by sorry

end SteeringCondExp
