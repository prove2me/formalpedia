-- Prove2me | Theorems.hex_be.hex_e9.Thm_Prove2MeFanTringaliPowerLengths_same_spectrum_both_monoids
-- name    : Prove2MeFanTringaliPowerLengths.same_spectrum_both_monoids
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:36:02.156289+00:00
-- url     : https://prove2.me/theorems/bee982de-7fbb-5a1b-a0ca-4da3ec5b3e5d
-- title:
--   One subset realizes each spectrum in both monoids
-- statement:
--   In any Dedekind-finite monoid containing an element with infinitely many distinct positive powers, for every nonempty finite set S of integers at least two there is one nonempty finite subset A meeting the units whose length set is S in each of the two finitary power monoids. [Original source](https://imsc.uni-graz.at/tringali/docs/Fan%26Tringali_-_PMs.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fan-tringali-power-monoid-lengths/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fan-tringali-power-monoid-lengths/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fan-tringali-power-monoid-lengths/LEAN.md)
-- source:
--   Fan and Tringali, Power monoids: A bridge between factorization theory and arithmetic combinatorics, §5, https://imsc.uni-graz.at/tringali/docs/Fan%26Tringali_-_PMs.pdf

import Definitions.hex_95.hex_fb.Def_Prove2MeFanTringaliPowerLengths

open Prove2MeFanTringaliPowerLengths

open scoped BigOperators

theorem Prove2MeFanTringaliPowerLengths.same_spectrum_both_monoids {H : Type*} [Monoid H] [DecidableEq H] [IsDedekindFiniteMonoid H]
    (_hH : ∃ u : H, (Set.range fun n : ℕ => u^(n+1)).Infinite)
    (S : Finset ℕ) (_hS : S.Nonempty) (_hmin : ∀ i ∈ S, 2 ≤ i) :
    ∃ A : Finset H, A.Nonempty ∧ MeetsUnits A ∧
      lengths A = (S : Set ℕ) ∧ restrictedLengths A = (S : Set ℕ) := by sorry
