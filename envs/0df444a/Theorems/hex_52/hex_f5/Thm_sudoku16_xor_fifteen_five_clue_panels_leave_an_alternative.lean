-- Prove2me | Theorems.hex_52.hex_f5.Thm_sudoku16_xor_fifteen_five_clue_panels_leave_an_alternative
-- name    : sudoku16_xor_fifteen_five_clue_panels_leave_an_alternative
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T16:42:30.927296+00:00
-- url     : https://prove2.me/theorems/52f589bf-e9bc-5738-97ca-3f77b7879439
-- title:
--   Five clues in each of fifteen XOR Sudoku panels leave an alternative, even when the last panel is fully revealed
-- statement:
--   Partition the explicit 16-by-16 XOR Sudoku into sixteen panels, each indexed by a band and a column position within a stack. Reveal all the entries of any one panel. In each of the other fifteen panels choose any five entries to reveal. These 91 revealed entries admit another valid completion. In particular any set with exactly five clues on fifteen of the panels still admits another completion even if the remaining panel is given in full. An independently checked finite hitting-set certificate on the fifteen panels establishes the computational obstruction. Formal verification of this stronger obstruction is the remaining part of the 82-clue lower bound.
-- source:
--   Finite obstruction for https://prove2.me/theorems/7c20469e-4960-51aa-9261-65af5041cace

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

theorem sudoku16_xor_fifteen_five_clue_panels_leave_an_alternative :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    ∀ e : Fin 4 × Fin 4, ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4),
      (∀ k : Fin 4 × Fin 4, k ≠ e →
        (Finset.univ.filter (fun t : Fin 4 × Fin 4 => (k.1,t.1,t.2,k.2) ∈ s)).card = 5) →
      ∃ other, valid other ∧ other ≠ grid ∧
        ∀ p, (p ∈ s ∨ (p.1,p.2.2.2) = e) → other p = grid p := by sorry
