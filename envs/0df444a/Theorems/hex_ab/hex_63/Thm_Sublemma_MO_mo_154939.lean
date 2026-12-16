-- Prove2me | Theorems.hex_ab.hex_63.Thm_Sublemma_MO_mo_154939
-- name    : Sublemma.MO.mo_154939
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:09.308355+00:00
-- url     : https://prove2.me/theorems/ab634d53-6136-5175-beb0-b57bb1c4b749
-- title:
--   Factoring a product of transpositions into two full cycles
-- statement:
--   For odd $k$, a permutation of $2k$ letters consisting of $k$ disjoint transpositions cannot be a product of two $2k$-cycles. On four letters, exactly two ordered pairs of four-cycles have product $(0\,1)(2\,3)$.
-- source:
--   https://mathoverflow.net/questions/154939

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_154939 :
    (∀ k : ℕ, Odd k → ∀ σ c₁ c₂ : Equiv.Perm (Fin (2 * k)),
      σ.cycleType = Multiset.replicate k 2 → c₁.cycleType = {2 * k} →
      c₂.cycleType = {2 * k} → c₁ * c₂ ≠ σ) ∧
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧
        p.1 * p.2 = Equiv.swap 0 1 * Equiv.swap 2 3)).card = 2 := by sorry
end Sublemma.MO
