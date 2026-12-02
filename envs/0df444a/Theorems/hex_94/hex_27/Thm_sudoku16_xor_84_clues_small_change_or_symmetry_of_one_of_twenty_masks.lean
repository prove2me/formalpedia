-- Prove2me | Theorems.hex_94.hex_27.Thm_sudoku16_xor_84_clues_small_change_or_symmetry_of_one_of_twenty_masks
-- name    : sudoku16_xor_84_clues_small_change_or_symmetry_of_one_of_twenty_masks
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:52:52.61963+00:00
-- url     : https://prove2.me/theorems/94275087-a2b2-5a64-b687-c0aeb5198620
-- title:
--   The 84-clue classification reduces to a small change or one of twenty explicit patterns up to symmetry
-- statement:
--   For every placement of 84 clues, either there is a second legal board changing at most sixteen cells outside the clues, or a cell permutation preserving Sudoku validity up to a symbol permutation takes the placement into one of the twenty explicit masks. The exhaustive computation uses necessary conditions from changes within a 16-cell panel and from 1,504 verified unavoidable sets; the latter have sizes 4, 8 or 12. The two partitions and transposition give 63 symmetry classes and reduce the final case to eight opposite-panel patterns. The classification is the outstanding formal enumeration step. The [twenty explicit alternative boards](https://prove2.me/theorems/050b35a2-6fa3-5490-a0ec-d5250f6cb034) already have an accepted Lean proof.
-- source:
--   Enumeration and reconstruction linked from https://prove2.me/theorems/72bac48d-18f9-5b17-af0e-d6e03ffbb24e

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

theorem sudoku16_xor_84_clues_small_change_or_symmetry_of_one_of_twenty_masks :
    let xor4 : Fin 4 → Fin 4 → Fin 4 := fun x y =>
      ⟨(x.val ^^^ y.val) % 4, Nat.mod_lt _ (by decide)⟩
    let grid : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4 :=
      fun (a,b,c,d) => (xor4 a d, xor4 b c)
    let valid := fun (g : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Fin 4 × Fin 4) =>
      (∀ a b c d c' d', g (a,b,c,d) = g (a,b,c',d') → c = c' ∧ d = d') ∧
      (∀ a b c d a' b', g (a,b,c,d) = g (a',b',c,d) → a = a' ∧ b = b') ∧
      (∀ a b c d b' d', g (a,b,c,d) = g (a,b',c,d') → b = b' ∧ d = d')
    let index := fun (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) => 64*p.1.val + 16*p.2.1.val + 4*p.2.2.1.val + p.2.2.2.val
    let masks : List Nat := [0x8412214868a15294164884292384481338a4583484438348c12916c2121c2c21,0x81622c18192442c11428a249418268153984483484638348c21511c2a21c1c22,0x8562241819a44281142ca241c1822815388448358443a348c21119c2221c1c62,0x83244a185842348114a62841412882953848843684934348c21151c22a1c1c22,0x822552884852258164909852234c8429114aa44181a44a124a190926942132c4,0x4a41214a18a4a41118a66c10416983482588182584525282c112829636081865,0x412a4a41a81414a11468a61481c369082815852854828252c381109616282865,0x84522588282552816298945243840c2918a44a41114aa4124903122ca4929164,0x88522548182552822549812692c0483414a44a81214aa411c22132944619294a,0x812552488852258229844c2352189064124aa48141a44a11c43221942629194a,0xc8162548682112c12384481386589424816152294c12218c3448849212854932,0x9442243888654381112cc6816182285442933844152882492c18811642c15922,0x982446384843258116c228851168c214413892442582384924851c12c2198162,0xc621124c885261812849851236844834845261281c21129c3184489342498522,0x982442384843258116c228851168c214413893442582384924851c12c2198162,0x9442243888254381112cc6816182285442933844153882492c18811642c15922,0x8413438432484838218c2c21c41212c112a4c8124169a5446941115a1a848423,0x83441483423838482c21812c14c2c21114caa61421854924611848529a1414a3,0x112c8641618228584982282544389241c26112c8181665842494591283498423,0x168228451168c2184429832494822851c11661c8282516842858941243944923]
    ∀ s : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4), s.card = 84 →
      (∃ o, valid o ∧ o ≠ grid ∧
        (Finset.univ.filter (fun p => o p ≠ grid p)).card ≤ 16 ∧
        Disjoint s (Finset.univ.filter (fun p => o p ≠ grid p))) ∨
      ∃ m ∈ masks, ∃ e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4 × Fin 4 × Fin 4), ∃ v : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4),
        (∀ p, v (grid (e p)) = grid p) ∧
        (∀ o, valid o → valid (fun p => v (o (e p)))) ∧
        ∀ p ∈ s, m.testBit (index (e p)) = true := by sorry
