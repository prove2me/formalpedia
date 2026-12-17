-- Prove2me | Theorems.hex_d6.hex_ab.Thm_OpCharQT_theorem_9
-- name    : OpCharQT.theorem_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:58.726037+00:00
-- url     : https://prove2.me/theorems/d6ab08b2-dbcf-55ff-895b-70442726282c
-- title:
--   Theorem 9: minimal right ideals contain idempotents $P$, and $P\bar SP$ is a compact group
-- statement:
--   Let $T$ be a nonempty compact Hausdorff topological semigroup (multiplication jointly continuous). Then:
--
--   1. $T$ contains a minimal right ideal $R$ (a nonempty $R$ with $RT\subseteq R$ containing no smaller such set), and $R$ contains an idempotent $P=P^2$;
--   2. for every idempotent $P$ lying in a minimal right ideal, $G_P:=PTP$ is a compact topological group with neutral element $P$: it is compact, closed under multiplication, $P$ is a two-sided identity on it, every element has an inverse in $G_P$, and inversion is continuous on $G_P$.
--
--   By Lemma 8 this applies to $T=\bar S$; the group $G_P=P\bar SP$ carries the representation theory of the rest of the paper.
--
--   Differences from the source:
--   - generalization: the semigroup S̄ of this paper (a "direct corollary of Theorem 16.3 and Lemma 16.1 of [26]") → every nonempty compact Hausdorff topological semigroup; reason: S̄ is a nonempty compact subsemigroup of the Hausdorff space End(W) by Lemma 8, so it is an instance
--   - reading: "G_P is a compact topological group, with neutral element P" → G_P compact, closed under multiplication, P a two-sided identity, inverses in G_P, inversion continuous on G_P; reason: the definition of a compact topological group; multiplication is continuous on T
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Theorem 9, p. 7

import Mathlib
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

namespace OpCharQT

/-- Theorem 9 (arXiv:2610.03694v2, p. 7; Eisner–Farkas–Haase–Nagel, Thm. 16.3, Lem. 16.1), for
every nonempty compact Hausdorff topological semigroup `T` (it applies to `S̄` by Lemma 8):
`T` has a minimal right ideal containing an idempotent `P`; and for every idempotent `P` lying in
a minimal right ideal, `G_P = P T P` is a compact topological group with neutral element `P`. -/
theorem theorem_9 {T : Type*} [Semigroup T] [TopologicalSpace T] [ContinuousMul T]
    [CompactSpace T] [T2Space T] [Nonempty T] :
    (∃ R : Set T, IsMinimalRightIdealIn Set.univ R ∧ ∃ P ∈ R, P * P = P) ∧
    ∀ P : T, IsMinIdempotent Set.univ P →
      IsCompact (GP Set.univ P) ∧
      (∀ g ∈ GP Set.univ P, ∀ h ∈ GP Set.univ P, g * h ∈ GP Set.univ P) ∧
      (∀ g ∈ GP Set.univ P, P * g = g ∧ g * P = g) ∧
      ∃ inv : T → T, (∀ g ∈ GP Set.univ P, inv g ∈ GP Set.univ P ∧ g * inv g = P ∧
          inv g * g = P) ∧ ContinuousOn inv (GP Set.univ P) := by sorry

end OpCharQT
