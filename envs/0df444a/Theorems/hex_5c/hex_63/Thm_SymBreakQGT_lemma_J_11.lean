-- Prove2me | Theorems.hex_5c.hex_63.Thm_SymBreakQGT_lemma_J_11
-- name    : SymBreakQGT.lemma_J_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:32.884578+00:00
-- url     : https://prove2.me/theorems/5c63ba48-27a3-5384-abb7-ba9210011ccc
-- title:
--   Lemma J.11 — complete reducibility for sets of Hermitian or anti-Hermitian operators
-- statement:
--   **Lemma J.11** (arXiv:2609.11926v3, SM p. 61). Let `W` be a finite-dimensional complex inner-product
--   space and `𝓜` a set of Hermitian or anti-Hermitian operators on `W`. Then `W` is an orthogonal direct
--   sum `W = ⊕^⊥_m W_m` of `𝓜`-invariant subspaces, each minimal (no `W_m` contains a nonzero proper
--   `𝓜`-invariant subspace); the summands are nonzero.
--
--   Differences from the source:
--   - encoding: orthogonal direct sum W = ⊕^⊥ W_m of minimal invariant subspaces → a finite family of pairwise orthogonal nonzero invariant submodules with supremum ⊤, each without nonzero proper invariant submodules; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.11, SM p. 61 (PDF 71)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.11** (arXiv:2609.11926v3, SM p. 61). Let `W` be a finite-dimensional complex inner-product
space and `𝓜` a set of Hermitian or anti-Hermitian operators on `W`. Then `W` is an orthogonal direct
sum `W = ⊕^⊥_m W_m` of `𝓜`-invariant subspaces, each minimal (no `W_m` contains a nonzero proper
`𝓜`-invariant subspace); the summands are nonzero. -/
theorem lemma_J_11 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (𝓜 : Set (W →ₗ[ℂ] W))
    (h𝓜 : ∀ A ∈ 𝓜, LinearMap.adjoint A = A ∨ LinearMap.adjoint A = -A) :
    ∃ (κ : Type) (_ : Fintype κ) (Wm : κ → Submodule ℂ W),
      (∀ i j, i ≠ j → Wm i ⟂ Wm j) ∧ (⨆ i, Wm i) = ⊤ ∧
      ∀ i, Wm i ≠ ⊥ ∧ (∀ A ∈ 𝓜, ∀ v ∈ Wm i, A v ∈ Wm i) ∧
        ∀ S : Submodule ℂ W, S ≤ Wm i → (∀ A ∈ 𝓜, ∀ v ∈ S, A v ∈ S) → S = ⊥ ∨ S = Wm i := by sorry

end SymBreakQGT
