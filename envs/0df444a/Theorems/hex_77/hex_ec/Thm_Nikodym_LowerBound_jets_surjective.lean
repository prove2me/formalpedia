-- Prove2me | Theorems.hex_77.hex_ec.Thm_Nikodym_LowerBound_jets_surjective
-- name    : Nikodym.LowerBound.jets_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:48.453549+00:00
-- url     : https://prove2.me/theorems/77ece4c0-42dc-505f-a3d3-3569e4a84ea6
-- title:
--   Lower Bound: jets surjective
-- statement:
--   Blueprint G02: the map `P_d → ∏ i, Q_{I, x i}(r)` is surjective for pairwise distinct
--   points `x i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L110-L114
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L110-L114

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
variable (I : Ideal (MvPolynomial (Fin d) K))

theorem Nikodym.LowerBound.jets_surjective (hx : Function.Injective x) (r : ℕ) :
    Function.Surjective (RingHom.pi fun i ↦ Ideal.Quotient.mk (jetIdeal I (x i) r)) := by sorry
