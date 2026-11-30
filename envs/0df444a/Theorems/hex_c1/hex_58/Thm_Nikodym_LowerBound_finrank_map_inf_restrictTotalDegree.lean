-- Prove2me | Theorems.hex_c1.hex_58.Thm_Nikodym_LowerBound_finrank_map_inf_restrictTotalDegree
-- name    : Nikodym.LowerBound.finrank_map_inf_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:07:24.633504+00:00
-- url     : https://prove2.me/theorems/c1588203-a3ee-5edc-b5cc-c23ed0307bd6
-- title:
--   Lower Bound: finrank map inf restrict Total Degree
-- statement:
--   Blueprint TR2: the `K'`-dimension of `(I.map ι) ⊓ P'_{≤t}` equals the `K`-dimension of
--   `I ⊓ P_{≤t}`: the base change of a `K`-basis of the latter is a `K'`-basis of the former.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L247-L309
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L247-L309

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

theorem Nikodym.LowerBound.finrank_map_inf_restrictTotalDegree (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    Module.finrank K' ((I.map ι).restrictScalars K' ⊓ restrictTotalDegree (Fin d) K' t :
        Submodule K' (MvPolynomial (Fin d) K')) =
      Module.finrank K (I.restrictScalars K ⊓ restrictTotalDegree (Fin d) K t :
        Submodule K (MvPolynomial (Fin d) K)) := by sorry
