-- Prove2me | Theorems.hex_b6.hex_21.Thm_Auto_mToK_terminalFibreIntegral
-- name    : Auto.mToK_terminalFibreIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:49:51.633131+00:00
-- url     : https://prove2.me/theorems/b621bd05-1308-55a6-afcd-253dd4de63ed
-- title:
--   Auto: m To K terminal Fibre Integral
-- statement:
--   A terminal `mToK` fibre integral is the corresponding diagonal `M` integral.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1547-L1640
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1547-L1640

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

theorem Auto.mToK_terminalFibreIntegral (d : ℕ) (M : MKernel (d + 1))
    (hM : MemW0 M) (z : RealVector (d + 1) × ℝ) :
    (∫ q : ℝ, mToK (d + 1) (by omega) M (z.1, z.2 - q)) =
      ∫ p : RealVector (d + 1), M (z.1 + p, p) := by sorry
