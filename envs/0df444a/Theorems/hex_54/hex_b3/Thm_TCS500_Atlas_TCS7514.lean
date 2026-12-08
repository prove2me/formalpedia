-- Prove2me | Theorems.hex_54.hex_b3.Thm_TCS500_Atlas_TCS7514
-- name    : TCS500.Atlas.TCS7514
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:09.118375+00:00
-- url     : https://prove2.me/theorems/54b3a454-2f46-578b-a9ef-69e8a1e8a87c
-- title:
--   Frankl's union-closed sets conjecture (TCS-7514)
-- statement:
--   For every finite set $U$ and every family $\mathcal F\subseteq 2^U$ containing a nonempty member and closed under union, is there an element $u\in U$ belonging to at least $|\mathcal F|/2$ members of $\mathcal F$?
--
--   The power set $2^U$ consists of all subsets of U. A family is a set of distinct subsets, with no multiplicities. Closure under union means that A and B in the family imply that their union is also in it. The frequency of u is the integer $|\{A\in\mathcal F:u\in A\}|$. Empty members are permitted, but the family consisting only of the empty set is excluded.
--
--   Prove in Lean that some element belongs to at least half the members of each permitted union-closed family. To refute the assertion, give one such finite family and prove that every element belongs to strictly fewer than half its members.
-- source:
--   TCS-7514, Frankl's union-closed sets conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7514. Justin Gilmer A constant lower bound for the union-closed sets conjecture, Statement, introduction and abstract. https://arxiv.org/abs/2211.09055. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/FranklUnionClosed/FranklCard.lean (TCS500.Frankl.P).

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

theorem TCS500.Atlas.TCS7514 :
    ∀ {α : Type*} [DecidableEq α] (U : Finset α) (F : Finset (Finset α)),
    (∀ A ∈ F, A ⊆ U) → (∃ A ∈ F, A.Nonempty) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      ∃ x ∈ U, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by sorry
