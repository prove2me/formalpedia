-- Prove2me | Theorems.hex_70.hex_19.Thm_Nikodym_LowerBound_affineHilbertPoly_map
-- name    : Nikodym.LowerBound.affineHilbertPoly_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:08:51.304134+00:00
-- url     : https://prove2.me/theorems/7019b7a0-54e1-5a7b-bb4a-99326a288914
-- title:
--   Lower Bound: affine Hilbert Poly map
-- statement:
--   Blueprint TR2: the affine Hilbert polynomial is invariant under base change.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L321-L325
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L321-L325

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

theorem Nikodym.LowerBound.affineHilbertPoly_map (I : Ideal (MvPolynomial (Fin d) K)) :
    affineHilbertPoly (I.map ι) = affineHilbertPoly I := by sorry
