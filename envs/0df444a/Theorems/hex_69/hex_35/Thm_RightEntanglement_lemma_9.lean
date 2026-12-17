-- Prove2me | Theorems.hex_69.hex_35.Thm_RightEntanglement_lemma_9
-- name    : RightEntanglement.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:15.048712+00:00
-- url     : https://prove2.me/theorems/6935443b-d7ab-5dbf-96d0-d4d5b06a36f2
-- title:
--   Lemma 9 — component matching: cross-zero products force $\sum_S E=\sum_T F$, a projection
-- statement:
--   Let $\{E_\alpha\}_{\alpha\in A}$ and $\{F_\beta\}_{\beta\in B}$ be POVMs (finite outcome sets) on the same complex Hilbert space, of any dimension, and let $S\subseteq A$, $T\subseteq B$. Suppose $E_\alpha F_\beta=0$ whenever ($\alpha\in S$, $\beta\notin T$) or ($\alpha\notin S$, $\beta\in T$). Then
--   $$\sum_{\alpha\in S}E_\alpha=\sum_{\beta\in T}F_\beta=:P,$$
--   and $P$ is an orthogonal projection.
--
--   Differences from the source:
--   - encoding: POVMs on a Hilbert space; P is a projection → finite families of positive operators summing to 1 on a complete complex inner product space; `IsStarProjection P` (self-adjoint idempotent); reason: the POVMs of the paper are indexed by finite answer sets; a sum of positive operators is self-adjoint, so a projection is an orthogonal projection
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Lemma 9, p. 17

import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps

namespace RightEntanglement

/-- Lemma 9 (component matching), arXiv:2610.06512v1, p. 17. Let `{E_α}_{α ∈ A}` and
`{F_β}_{β ∈ B}` be POVMs on the same (arbitrary, possibly infinite-dimensional) complex Hilbert
space and `S ⊆ A`, `T ⊆ B`. If `E_α F_β = 0` whenever `α ∈ S, β ∉ T` or `α ∉ S, β ∈ T`, then
`∑_{α ∈ S} E_α = ∑_{β ∈ T} F_β =: P` and `P` is a projection. -/
theorem lemma_9 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α β : Type*} [Fintype α] [Fintype β] (E : α → H →L[ℂ] H) (F : β → H →L[ℂ] H)
    (hE : IsPOVMOp E) (hF : IsPOVMOp F) (S : Finset α) (T : Finset β)
    (h : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → E a * F b = 0) :
    ∑ a ∈ S, E a = ∑ b ∈ T, F b ∧ IsStarProjection (∑ a ∈ S, E a) := by sorry

end RightEntanglement
