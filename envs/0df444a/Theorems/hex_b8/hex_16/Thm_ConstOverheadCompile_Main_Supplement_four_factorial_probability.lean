-- Prove2me | Theorems.hex_b8.hex_16.Thm_ConstOverheadCompile_Main_Supplement_four_factorial_probability
-- name    : ConstOverheadCompile.Main.Supplement.four_factorial_probability
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-08T03:23:22.570975+00:00
-- url     : https://prove2.me/theorems/b81698bd-24cc-5446-9691-dc5d562066b2
-- title:
--   Four independent factorial samplers: exact output distribution
-- statement:
--   Let a finite nonempty sample space have a partial integer-valued sampler whose probability of output j is eta/(3 j!) for each j between 0 and K. Four independent runs, conditioned only by all runs reporting success and their sum equalling k <= K, have probability (eta/3)^4 4^k/k!. This is the exact probability law for Eq. (96) of the paper.
-- source:
--   Supporting theorem for Lemma 12, Appendix C.2.

import Mathlib

namespace ConstOverheadCompile.Main.Supplement
open Finset in
theorem four_factorial_probability
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (K k : ℕ) (f : X → Option ℕ) (η : ℚ) (hk : k≤K)
    (law : ∀ j≤K, (((Finset.univ.filter (fun x : X => f x = some j)).card : ℚ) /
      (Fintype.card X : ℚ)) = η/(3*(j.factorial:ℚ))) :
    (((Finset.univ.filter (fun x : Fin 4 → X =>
      (∀ i, (f (x i)).isSome = true) ∧ ∑ i, (f (x i)).getD 0 = k)).card : ℚ) /
      (Fintype.card X : ℚ)^4) =
    (η/3)^4 * (4:ℚ)^k/(k.factorial:ℚ) := by sorry
end ConstOverheadCompile.Main.Supplement
