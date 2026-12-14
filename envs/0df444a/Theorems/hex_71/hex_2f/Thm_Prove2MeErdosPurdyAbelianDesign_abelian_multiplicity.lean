-- Prove2me | Theorems.hex_71.hex_2f.Thm_Prove2MeErdosPurdyAbelianDesign_abelian_multiplicity
-- name    : Prove2MeErdosPurdyAbelianDesign.abelian_multiplicity
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:29:16.640516+00:00
-- url     : https://prove2.me/theorems/712fcb38-de06-598c-93d6-e785092d064c
-- title:
--   One size occurs at least as many times as there are points
-- statement:
--   For a proper finite pairwise balanced design and any transitive action of an abelian group preserving the block family, at least v blocks share a common size. [Original source](https://www.erdosproblems.com/734) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-block-size-multiplicity/regularity.md)
-- source:
--   Erdős–Purdy, Question 734, point-transitive abelian case, https://www.erdosproblems.com/734

import Definitions.hex_32.hex_2b.Def_Prove2MeErdosPurdyAbelianDesign

open Prove2MeErdosPurdyAbelianDesign

open scoped BigOperators

theorem Prove2MeErdosPurdyAbelianDesign.abelian_multiplicity {V Γ : Type*} [Fintype V] [DecidableEq V] [CommGroup Γ] [MulAction Γ V]
    (B : Finset (Finset V)) (hV : 3 ≤ Fintype.card V) (hB : Design B)
    (hTrans : ∀ u v : V, ∃ g : Γ, g • u=v)
    (hAuto : ∀ g : Γ, ∀ T ∈ B, T.image (fun x => g • x) ∈ B) :
    ∃ k : ℕ, Fintype.card V ≤ (B.filter (fun T => T.card=k)).card := by sorry
