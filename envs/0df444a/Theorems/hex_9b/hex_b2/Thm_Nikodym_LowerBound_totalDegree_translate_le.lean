-- Prove2me | Theorems.hex_9b.hex_b2.Thm_Nikodym_LowerBound_totalDegree_translate_le
-- name    : Nikodym.LowerBound.totalDegree_translate_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:47.334443+00:00
-- url     : https://prove2.me/theorems/9bb269a1-3da6-44f1-9a02-b7c9b430d7ec
-- title:
--   Lower Bound: total Degree translate le
-- statement:
--   Blueprint TR6 (auxiliary): translation does not increase the total degree.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L370-L374
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L370-L374

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.totalDegree_translate_le (x : Fin d → K) (g : MvPolynomial (Fin d) K) :
    (translate x g).totalDegree ≤ g.totalDegree := by sorry
