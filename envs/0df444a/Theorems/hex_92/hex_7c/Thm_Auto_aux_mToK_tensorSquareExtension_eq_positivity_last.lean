-- Prove2me | Theorems.hex_92.hex_7c.Thm_Auto_aux_mToK_tensorSquareExtension_eq_positivity_last
-- name    : Auto.aux_mToK_tensorSquareExtension_eq_positivity_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:29:38.126984+00:00
-- url     : https://prove2.me/theorems/927c3ed9-6edf-5d8b-ad64-9bcaf5f47062
-- title:
--   Auto: aux m To K tensor Square Extension eq positivity last
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1753-L1870
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1753-L1870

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

theorem Auto.aux_mToK_tensorSquareExtension_eq_positivity_last (d : ℕ)
    (tildeM : MKernel (d + 1)) (htildeM : MemW0 tildeM)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    mToK (d + 1 + 1) (by omega)
      (tensorSquareExtension (d + 1 + 1) (by omega) (Fin.last (d + 1)) tildeM phi) =
      positivityKernel (d + 1) (mToK (d + 1) (by omega) tildeM) phi
        (Fin.last (d + 1)) := by sorry
