-- Prove2me | Theorems.hex_8e.hex_01.Thm_ThomasseCharbit_four_ballots_two_rotations
-- name    : ThomasseCharbit.four_ballots_two_rotations
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-01T06:05:48.554025+00:00
-- url     : https://prove2.me/theorems/8e01c530-46a7-5aa4-988e-c82e6f6103f4
-- title:
--   Thomassé–Charbit degree bound for four ballots with two cyclic rotations
-- statement:
--   Four voters strictly rank the same $m\ge 1$ candidates. Suppose one ballot is a cyclic rotation of another. The other two rankings are arbitrary. There is a candidate $v$ for whom fewer than $m/3$ opponents are ranked above $v$ by at least three voters.
--
--   Candidates are numbered in the order of the first ballot. The second starts at the specified cut, wraps around, and preserves circular order. The other two ballots are permutations. The cut may be zero, so the result also covers two identical rankings.
-- source:
--   Original restricted theorem and proof, “Two rotations and two arbitrary ballots,” theorem and disjoint-neighborhood argument (November 2026). The unrestricted four-order question appears in Pierre Charbit, doctoral thesis (2005), §5.3, printed p. 70, https://www.irif.fr/~charbit/Recherche/publis/these_en.pdf#page=74.

import Mathlib

theorem ThomasseCharbit.four_ballots_two_rotations {m : ℕ} (cut : Fin m) (r s : Equiv.Perm (Fin m)) :
    let ballots : List (Fin m → ℕ) := [
      fun x => x.val,
      fun x => if x.val < cut.val then m + x.val else x.val,
      fun x => (r x).val,
      fun x => (s x).val]
    ∃ v : Fin m, 3 * (Finset.univ.filter (fun a : Fin m =>
      3 ≤ ballots.countP (fun rank => decide (rank a < rank v)))).card < m := by sorry
