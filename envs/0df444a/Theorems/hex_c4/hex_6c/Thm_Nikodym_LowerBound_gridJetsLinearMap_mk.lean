-- Prove2me | Theorems.hex_c4.hex_6c.Thm_Nikodym_LowerBound_gridJetsLinearMap_mk
-- name    : Nikodym.LowerBound.gridJetsLinearMap_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:51.653438+00:00
-- url     : https://prove2.me/theorems/c46c3e12-4dcd-5a58-9485-e19bb96a0742
-- title:
--   Lower Bound: grid Jets Linear Map mk
-- statement:
--   Blueprint G03: the `x`-component of `gridJetsLinearMap I r` on the class of `f` is the jet of
--   `f` at `ι x`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L63-L66
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L63-L66

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
omit [Fintype F]

theorem Nikodym.LowerBound.gridJetsLinearMap_mk (f : MvPolynomial (Fin d) K) (x : Fin d → F) :
    gridJetsLinearMap I r (Ideal.Quotient.mk I f) x =
      Ideal.Quotient.mk (jetIdeal I (liftPt x) r) f := by sorry

attribute [defeq] Nikodym.LowerBound.gridJetsLinearMap_mk
