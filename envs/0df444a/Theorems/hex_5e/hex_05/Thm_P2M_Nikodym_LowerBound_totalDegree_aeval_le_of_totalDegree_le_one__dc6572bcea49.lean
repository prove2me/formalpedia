-- Prove2me | Theorems.hex_5e.hex_05.Thm_P2M_Nikodym_LowerBound_totalDegree_aeval_le_of_totalDegree_le_one__dc6572bcea49
-- name    : P2M_Nikodym_LowerBound_totalDegree_aeval_le_of_totalDegree_le_one__dc6572bcea49
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:03:26.856301+00:00
-- url     : https://prove2.me/theorems/5e0578ec-54ec-5c9c-8a80-9be080fdd13f
-- title:
--   P2 M Nikodym Lower Bound total Degree aeval le of total Degree le one  dc6572bcea49: P2 M Nikodym Lower Bound total Degree aeval le of total Degree le one  dc6572bcea49
-- statement:
--   Node A08 (step 5, auxiliary): substituting polynomials of total degree at most one does not
--   increase the total degree (a local copy of `totalDegree_aeval_le_of_totalDegree_le_one` from
--   `Algebra/BaseChange.lean`, which cannot be imported here).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L152-L165
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L152-L165

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}

theorem P2M_Nikodym_LowerBound_totalDegree_aeval_le_of_totalDegree_le_one__dc6572bcea49 {f : Fin k → MvPolynomial (Fin k) K}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (g : MvPolynomial (Fin k) K) :
    (aeval f g).totalDegree ≤ g.totalDegree := by sorry

alias «Nikodym».«LowerBound».«totalDegree_aeval_le_of_totalDegree_le_one'» := P2M_Nikodym_LowerBound_totalDegree_aeval_le_of_totalDegree_le_one__dc6572bcea49
