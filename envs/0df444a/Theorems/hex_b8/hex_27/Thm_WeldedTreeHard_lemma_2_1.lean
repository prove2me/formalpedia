-- Prove2me | Theorems.hex_b8.hex_27.Thm_WeldedTreeHard_lemma_2_1
-- name    : WeldedTreeHard.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:55.195738+00:00
-- url     : https://prove2.me/theorems/b82721fc-5afc-53a6-83cf-43a919a9f3dd
-- title:
--   Lemma 2.1 — the norm of a block-diagonal operator is the maximum norm of its blocks
-- statement:
--   Let $H$ be a finite-dimensional complex Hilbert space with an orthogonal direct-sum decomposition $H=H_1\oplus\cdots\oplus H_k$ ($k\ge1$) and $O:H\to H$ an operator with $O(H_i)\subseteq H_i$ for all $i$, $O_i:H_i\to H_i$ its restriction. Then $\|O\|=\max_{i\in[k]}\|O_i\|$ (operator norms).
--
--   Differences from the source:
--   - encoding: H = H_1 ⊕ ⋯ ⊕ H_k and O = O_1 ⊕ ⋯ ⊕ O_k → an internal orthogonal decomposition of a finite-dimensional inner-product space into subspaces indexed by a nonempty finite type, O preserving each, O_i its restriction; reason: the direct sum of Hilbert spaces is such a decomposition; [k] with k ≥ 1 is a nonempty finite index
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Lemma 2.1, p. 6

import Mathlib

set_option autoImplicit false

namespace WeldedTreeHard

/-- **Lemma 2.1** (Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 2.1, p. 6). Let `H = H_1 ⊕ ⋯ ⊕ H_k` be a
Hilbert space and `O : H → H` an operator such that `O = O_1 ⊕ ⋯ ⊕ O_k` where for all `i ∈ [k]`,
`O_i : H_i → H_i`. Then `‖O‖ = max_{i ∈ [k]} ‖O_i‖`.

**Formalization Note.** `H` is a finite-dimensional complex inner-product space (all Hilbert spaces are
finite-dimensional, p. 5) with an internal orthogonal direct-sum decomposition into subspaces `H_i`
indexed by a nonempty finite type (`[k]`, `k ≥ 1`); `O` maps each `H_i` into itself and `O_i` is its
restriction `H_i → H_i`; `‖·‖` is the operator norm. -/
theorem lemma_2_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (V : ι → Submodule ℂ E)
    (hV : OrthogonalFamily ℂ (fun i => V i) fun i => (V i).subtypeₗᵢ)
    (hint : DirectSum.IsInternal V) (O : E →L[ℂ] E) (hO : ∀ i, ∀ x ∈ V i, O x ∈ V i) :
    ‖O‖ = Finset.univ.sup' Finset.univ_nonempty
      (fun i => ‖LinearMap.toContinuousLinearMap
        (LinearMap.restrict (O : E →ₗ[ℂ] E) (hO i))‖) := by sorry

end WeldedTreeHard
