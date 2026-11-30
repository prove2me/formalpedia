-- Prove2me | Theorems.hex_b2.hex_80.Thm_Auto_aux_mainTwisted_four_family_aggregation
-- name    : Auto.aux_mainTwisted_four_family_aggregation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:15:53.940237+00:00
-- url     : https://prove2.me/theorems/b28095a7-7585-5006-ac09-200f0f72ba5d
-- title:
--   Auto: aux main Twisted four family aggregation
-- statement:
--   Pure ENNReal bookkeeping for the final four-family square estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11999-L12039
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11999-L12039

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology

theorem Auto.aux_mainTwisted_four_family_aggregation
    {R E0 E1 E2 E3 : ℝ≥0∞} {C0 C1 C2 C3 : ℝ}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (h0 : E0 ≤ ENNReal.ofReal C0 * R)
    (h1 : E1 ≤ (64 : ℝ≥0∞) * (ENNReal.ofReal C1 * R))
    (h2 : E2 ≤ ENNReal.ofReal C2 * R)
    (h3 : E3 ≤ (64 : ℝ≥0∞) * (ENNReal.ofReal C3 * R)) :
    (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3) ≤
      ENNReal.ofReal (4 * (C0 + 64 * C1 + C2 + 64 * C3)) * R := by sorry
