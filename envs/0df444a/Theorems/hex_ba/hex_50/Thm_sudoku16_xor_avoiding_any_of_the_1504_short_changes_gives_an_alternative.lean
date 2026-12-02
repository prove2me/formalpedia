-- Prove2me | Theorems.hex_ba.hex_50.Thm_sudoku16_xor_avoiding_any_of_the_1504_short_changes_gives_an_alternative
-- name    : sudoku16_xor_avoiding_any_of_the_1504_short_changes_gives_an_alternative
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T20:51:24.247282+00:00
-- url     : https://prove2.me/theorems/ba50ad0c-29d5-5873-99e1-dd40455bdf97
-- title:
--   Every one of 1,504 short changes makes an 84-clue placement ambiguous if missed
-- statement:
--   For the explicit 16 × 16 XOR Sudoku, each of 28 listed masks is the support of a verified change. Independent translations of the four binary-pair coordinates give the 1,504 distinct supports used by the 84-clue classification. Any set of clues missing one of these translated masks agrees with a second valid board that changes at most sixteen cells. The proof checks the boards against all 48 Sudoku houses and transports them to arbitrary placements. [Global coverage question](https://prove2.me/theorems/94275087-a2b2-5a64-b687-c0aeb5198620).
-- source:
--   https://prove2.me/theorems/94275087-a2b2-5a64-b687-c0aeb5198620

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

theorem sudoku16_xor_avoiding_any_of_the_1504_short_changes_gives_an_alternative :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let shift := fun (t p : Fin 4 × Fin 4 × Fin 4 × Fin 4) =>
      (xor4 p.1 t.1,xor4 p.2.1 t.2.1,xor4 p.2.2.1 t.2.2.1,xor4 p.2.2.2 t.2.2.2)
    let masks : List Nat := [0x30000000000000003,0x500000000000000000000000000000005,0x9000000000000000000000000000000000000000000000009,0x110011,0x10100000101,0x1001000000001001,0x2100120000000000120021,0x41001400000000000000000000000000140041,0x810018000000000000000000000000000000000000000000180081,0x201000001020000010200000201,0x4010000010400000000000000000000010400000401,0x80100000108000000000000000000000000000000000000010800000801,0x20010000000010021002000000002001,0x400100000000100400000000000000001004000000004001,0x8001000000001008000000000000000000000000000000001008000000008001,0xb000000000000000e000000000000000d0000000000000007,0xd000000000000000b000000000000000e0000000000000007,0x3100320000000000230013,0x301000003020000020300000103,0x30010000000030022003000000001003,0x51005400000000000000000000000000450015,0x5010000050400000000000000000000040500000105,0x500100000000500400000000000000004005000000001005,0x910098000000000000000000000000000000000000000000890019,0x90100000908000000000000000000000000000000000000080900000109,0x9001000000009008000000000000000000000000000000008009000000001009,0x1011111011010111,0x1101101111100111]
    ∀ m ∈ masks, ∀ (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)),
      (∀ p ∈ s, m.testBit (index (shift t p)) = false) →
      ∃ g, valid g ∧ g ≠ grid ∧
        (Finset.univ.filter (fun p => g p ≠ grid p)).card ≤ 16 ∧
        Disjoint s (Finset.univ.filter (fun p => g p ≠ grid p)) := by sorry
