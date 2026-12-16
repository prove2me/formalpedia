-- Prove2me | Theorems.hex_52.hex_42.Thm_Sublemma_Combinatorics_GraphCounting_pOK_cons
-- name    : Sublemma.Combinatorics.GraphCounting.pOK_cons
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T05:26:08.504642+00:00
-- url     : https://prove2.me/theorems/52424401-0d87-5e05-98d1-0c11ce8d0488
-- title:
--   Consecutive path constraint on Fin.cons
-- statement:
--   Prepending a colour $b$ to a sequence $g : \text{Fin}\, n \to C$ satisfies the consecutive constraint $R$ if and only if $R(b, g(0))$ holds (when $n > 0$) and $g$ itself satisfies the consecutive constraint.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/GraphCounting.lean

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_80.hex_ba.Def_Sublemma_GraphCounting_pOK

namespace Sublemma.Combinatorics.GraphCounting
theorem pOK_cons {C : Type*} (R : C → C → Prop) {n : ℕ} (b : C) (g : Fin n → C) :
    pOK R (Fin.cons b g : Fin (n + 1) → C) ↔
      (∀ h : 0 < n, R b (g ⟨0, h⟩)) ∧ pOK R g := by sorry
end Sublemma.Combinatorics.GraphCounting
