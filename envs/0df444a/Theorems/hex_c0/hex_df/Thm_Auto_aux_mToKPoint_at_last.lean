-- Prove2me | Theorems.hex_c0.hex_df.Thm_Auto_aux_mToKPoint_at_last
-- name    : Auto.aux_mToKPoint_at_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:50:46.43313+00:00
-- url     : https://prove2.me/theorems/c0df0077-8194-57f6-b070-a10b0d01b6bc
-- title:
--   Auto: aux m To KPoint at last
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1734-L1747
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1734-L1747

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToKPoint_at_last (d : ℕ)
    (z : RealVector (d + 2) × ℝ) (q : ℝ) (r : RealVector d) :
    ((mToKPoint (d + 2) (by omega) z
        ((aux_lastFibreEquiv d z.2).symm (q, r))).1 (Fin.last (d + 1)),
      (mToKPoint (d + 2) (by omega) z
        ((aux_lastFibreEquiv d z.2).symm (q, r))).2 (Fin.last (d + 1))) =
      (z.1 (Fin.last (d + 1)) + q, q) := by sorry
