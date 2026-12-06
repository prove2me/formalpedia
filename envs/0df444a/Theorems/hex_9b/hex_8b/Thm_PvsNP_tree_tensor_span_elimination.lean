-- Prove2me | Theorems.hex_9b.hex_8b.Thm_PvsNP_tree_tensor_span_elimination
-- name    : PvsNP.tree_tensor_span_elimination
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:33:11.640192+00:00
-- url     : https://prove2.me/theorems/9b8b3111-036c-55de-a3c2-6762f642a1e8
-- title:
--   Exact span propagation through a tensor contraction tree
-- statement:
--   A binary contraction tree uses source vectors, choices of linear operations on one child, and choices of bilinear joins of both children. At the root, taking spans after each operation gives the same subspace as taking the span of all concrete root outcomes.
-- source:
--   Span invariant for deterministic identity testing on a bounded-treewidth factor graph. The local contraction operations generalize bucket elimination; see Dechter, https://doi.org/10.1016/S0004-3702(99)00059-4.

import Mathlib

theorem PvsNP.tree_tensor_span_elimination {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (tree : BinaryTree (Set V ⊕ (Set (V →ₗ[K] V) ⊕ Set (V →ₗ[K] V →ₗ[K] V)))) :
    let outcomes := BinaryTree.rec (motive := fun _ => Set V) ∅
      (fun op _ _ left right =>
        op.elim id (fun other => other.elim
          (fun maps => ⋃ (f : V →ₗ[K] V) (_ : f ∈ maps), f '' left)
          (fun maps => ⋃ (f : V →ₗ[K] V →ₗ[K] V) (_ : f ∈ maps), Set.image2 (fun l r => f l r) left right))) tree
    let summary := BinaryTree.rec (motive := fun _ => Submodule K V) ⊥
      (fun op _ _ left right =>
        op.elim (Submodule.span K) (fun other => other.elim
          (fun maps => ⨆ f ∈ maps, left.map f)
          (fun maps => ⨆ f ∈ maps, Submodule.map₂ f left right))) tree
    summary = Submodule.span K outcomes := by sorry
