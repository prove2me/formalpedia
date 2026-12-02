-- Prove2me | Theorems.hex_70.hex_97.Thm_sudoku16_xor_84_defining_clues_have_one_of_64_panel_weight_distributions
-- name    : sudoku16_xor_84_defining_clues_have_one_of_64_panel_weight_distributions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T21:42:14.686167+00:00
-- url     : https://prove2.me/theorems/70971265-7c39-5fd2-9158-ff8cc3f75308
-- title:
--   Only 64 panel distributions can occur in an 84-clue defining set for the XOR Sudoku
-- statement:
--   Cut the explicit 16 × 16 XOR Sudoku into sixteen panels of sixteen cells, in either of the two indicated directions. If 84 clues determine the grid uniquely, each panel must contain at least five clues. The four remaining clues determine one of sixty-four displayed distributions after an XOR-preserving relabelling. The proof covers all four clues in the same panel and each way to spread them across two, three or four panels. This establishes that the distribution list is exhaustive. The [84-clue coverage question](https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331) also requires classifying the positions of the clues within these panels.
-- source:
--   https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

theorem sudoku16_xor_84_defining_clues_have_one_of_64_panel_weight_distributions :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card=84 →
      (∀ g, valid g → (∀ p∈s, g p=grid p) → g=grid) →
      ∀ dir : Bool,
        let w := fun i : Fin 16 =>
          let a : Fin 4 := ⟨i.val/4,by have := i.isLt; omega⟩
          let d : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
          (Finset.univ.filter (fun t : Fin 4 × Fin 4 =>
            (if dir then (a,t.1,t.2,d) else (t.1,a,d,t.2)) ∈ s)).card
    ∃ a b c d : Fin 16, (∀ i, w i = 5 + ([a,b,c,d].count i)) ∧
      ∃ perm ∈ ([0xfedcba9876543210,0xefcdab8967452301,0xdcfe98ba54761032,0xcdef89ab45670123,0xba98fedc32107654,0xab89efcd23016745,0x98badcfe10325476,0x89abcdef01234567,0x76543210fedcba98,0x67452301efcdab89,0x54761032dcfe98ba,0x45670123cdef89ab,0x32107654ba98fedc,0x23016745ab89efcd,0x1032547698badcfe,0x123456789abcdef,0xab98efdc67542310,0xba89fecd76453201,0x89bacdfe45760132,0x98abdcef54671023,0xefdcab9823106754,0xfecdba8932017645,0xcdfe89ba01324576,0xdcef98ab10235467,0x23106754efdcab98,0x32017645fecdba89,0x1324576cdfe89ba,0x10235467dcef98ab,0x67542310ab98efdc,0x76453201ba89fecd,0x4576013289bacdfe,0x5467102398abdcef,0xfdec7564b9a83120,0xecfd6475a8b92031,0xdfce57469b8a1302,0xcedf46578a9b0213,0xb9a83120fdec7564,0xa8b92031ecfd6475,0x9b8a1302dfce5746,0x8a9b0213cedf4657,0x7564fdec3120b9a8,0x6475ecfd2031a8b9,0x5746dfce13029b8a,0x4657cedf02138a9b,0x3120b9a87564fdec,0x2031a8b96475ecfd,0x13029b8a5746dfce,0x2138a9b4657cedf,0x5764dfec9ba81320,0x4675cefd8ab90231,0x7546fdceb98a3102,0x6457ecdfa89b2013,0x13209ba8dfec5764,0x2318ab9cefd4675,0x3102b98afdce7546,0x2013a89becdf6457,0xdfec576413209ba8,0xcefd467502318ab9,0xfdce75463102b98a,0xecdf64572013a89b,0x9ba813205764dfec,0x8ab902314675cefd,0xb98a31027546fdce,0xa89b20136457ecdf,0xa9b86574edfc2130,0xb8a97465fced3021,0x8b9a4756cfde0312,0x9a8b5647decf1203,0xedfc2130a9b86574,0xfced3021b8a97465,0xcfde03128b9a4756,0xdecf12039a8b5647,0x2130edfc6574a9b8,0x3021fced7465b8a9,0x312cfde47568b9a,0x1203decf56479a8b,0x6574a9b82130edfc,0x7465b8a93021fced,0x47568b9a0312cfde,0x56479a8b1203decf,0x56749ab8defc1230,0x47658ba9cfed0321,0x7456b89afcde3012,0x6547a98bedcf2103,0x1230defc9ab85674,0x321cfed8ba94765,0x3012fcdeb89a7456,0x2103edcfa98b6547,0xdefc123056749ab8,0xcfed032147658ba9,0xfcde30127456b89a,0xedcf21036547a98b,0x9ab856741230defc,0x8ba947650321cfed,0xb89a74563012fcde,0xa98b65472103edcf] : List Nat),
        (16^((perm >>> (4*((a.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((b.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((c.val ^^^ a.val)%16)))%16) +
         16^((perm >>> (4*((d.val ^^^ a.val)%16)))%16)) ∈ ([0x4,0x1111,0x10111,0x1000111,0x10000111,0x211,0x110011,0x1010011,0x100010011,0x1000010011,0x10000010011,0x100000010011,0x20011,0x11000011,0x101000011,0x1001000011,0x10001000011,0x100001000011,0x2000011,0x1100000011,0x100100000011,0x1000100000011,0x10000100000011,0x100000100000011,0x1000000100000011,0x200000011,0x110000000011,0x100010000000011,0x1000010000000011,0x20000000011,0x10021,0x100021,0x1000021,0x100000021,0x1000000021,0x10000000021,0x100000000021,0x31,0x1000100010001,0x10000100010001,0x200010001,0x10001000010001,0x100001000010001,0x2000010001,0x100010000010001,0x1000010000010001,0x20000010001,0x1000020001,0x10000020001,0x100000020001,0x30001,0x1000010000100001,0x20000100001,0x100100000100001,0x200000100001,0x100000200001,0x300001,0x10100001000001,0x200001000001,0x3000001,0x22,0x20002,0x200002,0x2000002] : List Nat) := by sorry
