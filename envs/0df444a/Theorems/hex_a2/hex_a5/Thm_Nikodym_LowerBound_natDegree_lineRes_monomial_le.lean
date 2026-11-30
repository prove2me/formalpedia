-- Prove2me | Theorems.hex_a2.hex_a5.Thm_Nikodym_LowerBound_natDegree_lineRes_monomial_le
-- name    : Nikodym.LowerBound.natDegree_lineRes_monomial_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:38:34.563978+00:00
-- url     : https://prove2.me/theorems/a2a5f08a-cf61-4323-a09c-8468620cb538
-- title:
--   Lower Bound: nat Degree line Res monomial le
-- statement:
--   Blueprint F04: `deg (res_{b,v} (monomial α a)) ≤ |α|`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L142-L154
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L142-L154

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.natDegree_lineRes_monomial_le (α : Fin d →₀ ℕ) (a : K) :
    (lineRes b v (monomial α a)).natDegree ≤ α.degree := by sorry
