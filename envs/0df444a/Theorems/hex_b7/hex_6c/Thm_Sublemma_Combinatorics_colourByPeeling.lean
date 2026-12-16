-- Prove2me | Theorems.hex_b7.hex_6c.Thm_Sublemma_Combinatorics_colourByPeeling
-- name    : Sublemma.Combinatorics.colourByPeeling
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T02:58:28.186683+00:00
-- url     : https://prove2.me/theorems/b76c9205-8a54-59ce-b5a8-2b4678949488
-- title:
--   Colouring by degeneracy peeling
-- statement:
--   Let $R$ be a symmetric, irreflexive decidable relation on a type $\alpha$, and let $k > 0$.
--
--   $$\bigl(\forall T \subseteq S,\; T \neq \emptyset \land (\forall v \in T,\; |\{u \in T : R(v,u)\}| \ge k) \implies \exists c : \alpha \to [k],\; \forall u,v \in T,\; R(u,v) \implies c(u) \neq c(v)\bigr) \implies \exists c : \alpha \to [k],\; \forall u,v \in S,\; R(u,v) \implies c(u) \neq c(v)$$
--
--   This general degeneracy-peeling principle reduces proper $k$-colouring of any finite conflict set $S$ to colouring its nonempty $k$-cores.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/Peeling.lean

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace Sublemma.Combinatorics
theorem colourByPeeling {α : Type*} {R : α → α → Prop} [DecidableRel R] {k : ℕ} (hsymm : Std.Symm R) (hirr : Std.Irrefl R) (hk : 0 < k) (S : Finset α) (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (R v)).card) → ∃ c : α → Fin k, ∀ u ∈ T, ∀ v ∈ T, R u v → c u ≠ c v) : ∃ c : α → Fin k, ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v := by sorry
end Sublemma.Combinatorics
