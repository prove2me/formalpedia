-- Prove2me | Theorems.hex_cd.hex_d2.Thm_Nikodym_LowerBound_sum_smul_map_coeffProj
-- name    : Nikodym.LowerBound.sum_smul_map_coeffProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:38.09914+00:00
-- url     : https://prove2.me/theorems/cdd2b337-6998-5cf0-ae46-6e0fc2644254
-- title:
--   Lower Bound: sum smul map coeff Proj
-- statement:
--   Blueprint TR0: decomposition of `g' : P'` along a `K`-basis `b` of `K'`: for any finset `s`
--   containing the `b`-supports of all coefficients of `g'`,
--   `g' = ∑ j ∈ s, b j • ι (coeffProj (b.coord j) g')`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L148-L163
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L148-L163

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

theorem Nikodym.LowerBound.sum_smul_map_coeffProj {β : Type*} (b : Module.Basis β K K')
    (g' : MvPolynomial (Fin d) K') {s : Finset β}
    (hs : ∀ α ∈ g'.support, (b.repr (g'.coeff α)).support ⊆ s) :
    ∑ j ∈ s, b j • ι (coeffProj (b.coord j) g') = g' := by sorry
