-- Prove2me | Theorems.hex_6f.hex_03.Thm_FiniteIterateRange_stabilization_bound
-- name    : FiniteIterateRange.stabilization_bound
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T19:05:33.874517+00:00
-- url     : https://prove2.me/theorems/6f03634c-5c11-56a4-a202-4906ef4a37b0
-- title:
--   Sharp stabilization of the image of a finite self-map
-- statement:
--   Let $f:S\to S$ be a map on a finite set of size $N$. At every depth $m\ge N-1$, the image of $f^m$ is exactly the set of periodic points of $f$. For $N=0$ the bound uses subtraction truncated at zero.
--
--   The bound is sharp. For every $n\ge1$ and $m<n$, there is a map on a set of size $n+1$ whose image at depth $m$ still contains a nonperiodic point.
-- source:
--   Finite-map cycle criterion, Lean handoff P31. The proof uses the finite pigeonhole principle and Mathlib Function.bijOn_periodicPts.

import Mathlib
open Function Set

theorem FiniteIterateRange.stabilization_bound {α : Type*} [Fintype α] (f : α → α) :
    (∀ m : ℕ, Fintype.card α - 1 ≤ m → Set.range (f^[m]) = Function.periodicPts f) ∧
    (∀ n m : ℕ, m < n →
      ∃ g : Fin (n + 1) → Fin (n + 1), Set.range (g^[m]) ≠ Function.periodicPts g) := by sorry
