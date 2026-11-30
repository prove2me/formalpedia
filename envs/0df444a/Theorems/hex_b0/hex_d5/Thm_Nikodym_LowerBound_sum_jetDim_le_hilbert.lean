-- Prove2me | Theorems.hex_b0.hex_d5.Thm_Nikodym_LowerBound_sum_jetDim_le_hilbert
-- name    : Nikodym.LowerBound.sum_jetDim_le_hilbert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:11:13.302466+00:00
-- url     : https://prove2.me/theorems/b0d5d3f1-cb08-4054-aaa4-f4ec7b83796a
-- title:
--   Lower Bound: sum jet Dim le hilbert
-- statement:
--   Blueprint G03: `∑_{x ∈ F^d} j_{I, ι x}(r) ≤ H_I(U)` with `U = q (r - 1) + d (q - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L113-L118
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L113-L118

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

theorem Nikodym.LowerBound.sum_jetDim_le_hilbert :
    ∑ x : Fin d → F, jetDim I (liftPt x) r ≤
      hilbert I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)) := by sorry
