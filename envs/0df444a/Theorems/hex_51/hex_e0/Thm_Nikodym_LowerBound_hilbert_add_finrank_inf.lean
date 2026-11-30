-- Prove2me | Theorems.hex_51.hex_e0.Thm_Nikodym_LowerBound_hilbert_add_finrank_inf
-- name    : Nikodym.LowerBound.hilbert_add_finrank_inf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:55.036161+00:00
-- url     : https://prove2.me/theorems/51e065fc-823e-52a6-936b-dd33cdb561d7
-- title:
--   Lower Bound: hilbert add finrank inf
-- statement:
--   Blueprint TR2: rank–nullity for the restriction of `P → P ⧸ I` to `P_{≤t}`:
--   `hilbert I t + dim_K (I ⊓ P_{≤t}) = (t + d).choose d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L228-L243
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L228-L243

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

theorem Nikodym.LowerBound.hilbert_add_finrank_inf (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert I t + Module.finrank K (I.restrictScalars K ⊓ restrictTotalDegree (Fin d) K t :
      Submodule K (MvPolynomial (Fin d) K)) = (t + d).choose d := by sorry
