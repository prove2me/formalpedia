-- Prove2me | Theorems.hex_6d.hex_81.Thm_Nikodym_LowerBound_hilbert_mul_choose_le
-- name    : Nikodym.LowerBound.hilbert_mul_choose_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:32:34.228616+00:00
-- url     : https://prove2.me/theorems/6d814d31-4692-5027-a516-219bd169bffa
-- title:
--   Lower Bound: hilbert mul choose le
-- statement:
--   Blueprint H03: the normalized cumulative Hilbert inequality
--   `H_I(u) * (t + d).choose d ≤ H_I(t) * (u + d).choose d` for `t ≤ u`, for every ideal `I` (no
--   primality or homogeneity assumption), as a natural-number inequality.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L170-L173
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L170-L173

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.hilbert_mul_choose_le {I : Ideal (MvPolynomial (Fin d) K)} {t u : ℕ} (htu : t ≤ u) :
    hilbert I u * (t + d).choose d ≤ hilbert I t * (u + d).choose d := by sorry
