-- Prove2me | Theorems.hex_89.hex_87.Thm_Nikodym_LowerBound_totalDegree_aeval_le_of_totalDegree_le_one
-- name    : Nikodym.LowerBound.totalDegree_aeval_le_of_totalDegree_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:34.420372+00:00
-- url     : https://prove2.me/theorems/8987c375-00c5-5c6d-ad33-502192ca1c82
-- title:
--   Lower Bound: total Degree aeval le of total Degree le one
-- statement:
--   Blueprint TR6 (auxiliary): substituting polynomials of total degree at most one does not
--   increase the total degree.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L354-L367
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L354-L367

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

theorem Nikodym.LowerBound.totalDegree_aeval_le_of_totalDegree_le_one {f : Fin d → MvPolynomial (Fin d) K}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (g : MvPolynomial (Fin d) K) :
    (aeval f g).totalDegree ≤ g.totalDegree := by sorry
