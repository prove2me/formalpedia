-- Prove2me | Theorems.hex_85.hex_73.Thm_Nikodym_LowerBound_eventually_sum_choose_le_hilbert
-- name    : Nikodym.LowerBound.eventually_sum_choose_le_hilbert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:44:32.021508+00:00
-- url     : https://prove2.me/theorems/8573bfa1-3d82-5372-a921-ef74f0017f51
-- title:
--   Lower Bound: eventually sum choose le hilbert
-- statement:
--   The lower bound of `exists_hilbert_bounds` (a sum over the `i` with `e i ≤ t`) in the eventual
--   form used by `Algebra/Degree.lean`: for `t ≥ ∑ i, e i` every `i` qualifies.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L35-L46
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L35-L46

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.eventually_sum_choose_le_hilbert {I : Ideal (MvPolynomial (Fin d) K)} {Δ : ℕ}
    {e : Fin Δ → ℕ}
    (hlow : ∀ t, ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≤ t),
      (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t) :
    ∀ᶠ t : ℕ in Filter.atTop,
      ∑ i, (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t := by sorry
