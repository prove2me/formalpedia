-- Prove2me | Theorems.hex_5f.hex_7d.Thm_APFPaper5_K3_ThreeFourFive_never_returns
-- name    : APFPaper5.K3.ThreeFourFive.never_returns
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-17T06:25:36.460481+00:00
-- url     : https://prove2.me/theorems/5f7d176a-f233-42b6-b131-dfa0fff9c366
-- title:
--   never returns
-- statement:
--   Result: never returns. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem never_returns (n : ℕ) (hn : 1 ≤ n) : ¬ ((pw n).1 = 5 ^ n ∧ (pw n).2 = 0)
--   ```
--
--   Module context and limits: Integer recurrences for powers of 3+4i prove nonzero coordinates, distinct rational-circle points and no finite state realization of that orbit. Injective self-maps on finite types are periodic. The angle is chosen; density, a continuum, physical states and K3 are not established.
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K3_the_345_turn_never_returns_and_never_turns_a_side_over:126; pullbacks v46; source SHA-256 e73854102ad9e697e4bfaad3364866c49b0773357cf47209b364d0dccad08f7f']

import Definitions.hex_6c.hex_c1.Def_APFPaper5_K3_the_345_turn_never_returns_and_never_turns_a_side_over_Vocabulary
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Prod
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false

theorem APFPaper5.K3.ThreeFourFive.never_returns :
∀ (n : Nat) (hn : @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n),
  Not
    (And
      (@Eq.{1} Int (@Prod.fst.{0, 0} Int Int (APFPaper5.K3.ThreeFourFive.pw n))
        (@HPow.hPow.{0, 0, 0} Int Nat Int
          (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid)))
          (@OfNat.ofNat.{0} Int (nat_lit 5) (@instOfNat (nat_lit 5))) n))
      (@Eq.{1} Int (@Prod.snd.{0, 0} Int Int (APFPaper5.K3.ThreeFourFive.pw n))
        (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))))) := by sorry
