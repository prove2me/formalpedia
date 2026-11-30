-- Prove2me | Theorems.hex_9f.hex_ef.Thm_Auto_aux_mainTwisted_scaleDiff_tendsto_zero_L2
-- name    : Auto.aux_mainTwisted_scaleDiff_tendsto_zero_L2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:15:33.125267+00:00
-- url     : https://prove2.me/theorems/9fef8255-db26-590f-8b9c-4bf2971fb654
-- title:
--   Auto: aux main Twisted scale Diff tendsto zero L2
-- statement:
--   The Auto construction uses the aux main Twisted scale Diff tendsto zero L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11598-L11636
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11598-L11636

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

theorem Auto.aux_mainTwisted_scaleDiff_tendsto_zero_L2
    {g : ℕ → ℝ → ℝ} (hmem : ∀ N, MemLp (g N) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm (g N) 2 volume) atTop (nhds 0))
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun N ↦ eLpNorm
      (aux_oneRescaled s (g N) - aux_oneRescaled r (g N)) 2 volume)
      atTop (nhds 0) := by sorry
