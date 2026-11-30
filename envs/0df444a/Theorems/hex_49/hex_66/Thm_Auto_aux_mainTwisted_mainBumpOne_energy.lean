-- Prove2me | Theorems.hex_49.hex_66.Thm_Auto_aux_mainTwisted_mainBumpOne_energy
-- name    : Auto.aux_mainTwisted_mainBumpOne_energy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:42.385204+00:00
-- url     : https://prove2.me/theorems/49666299-f50f-47e5-85f8-ac766a55477b
-- title:
--   Auto: aux main Twisted main Bump One energy
-- statement:
--   Exact conversion of `mainBumpOne` to the terminal component-energy shape.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12176-L12183
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L12176-L12183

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

theorem Auto.aux_mainTwisted_mainBumpOne_energy {n J : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n)
    (t : aux_scaleChain J) (hJ : 0 < J) :
    ∑ j : Fin J, (aux_mainTwisted_jumpNorm f.1 t j (fun x ↦ b.phi0 x)) ^ 2 ≤
      ENNReal.ofReal (C_mainBumpOne n) *
        ENNReal.ofReal ((J : ℝ) ^ variationExponent n) := by sorry
