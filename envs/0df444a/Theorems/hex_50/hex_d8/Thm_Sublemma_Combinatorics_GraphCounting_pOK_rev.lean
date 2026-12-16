-- Prove2me | Theorems.hex_50.hex_d8.Thm_Sublemma_Combinatorics_GraphCounting_pOK_rev
-- name    : Sublemma.Combinatorics.GraphCounting.pOK_rev
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T05:14:47.848206+00:00
-- url     : https://prove2.me/theorems/50d8fa2e-9072-5d97-88e9-0e55d9a74c11
-- title:
--   Reversing a path preserves symmetric constraints
-- statement:
--   When $R$ is symmetric ($R(a,b) \iff R(b,a)$), reversing a sequence $f : \text{Fin}\, n \to C$ preserves satisfaction of the consecutive constraint $R$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/GraphCounting.lean

import Mathlib.Data.Fin.Basic
import Definitions.hex_80.hex_ba.Def_Sublemma_GraphCounting_pOK

namespace Sublemma.Combinatorics.GraphCounting
theorem pOK_rev {C : Type*} (R : C → C → Prop) (hR : ∀ a b, R a b ↔ R b a) {n : ℕ}
    (f : Fin n → C) : pOK R (f ∘ Fin.rev) ↔ pOK R f := by sorry
end Sublemma.Combinatorics.GraphCounting
