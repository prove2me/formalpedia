-- Prove2me | Theorems.hex_bf.hex_a3.Thm_Auto_aux_mainTwisted_jump_norm_le_tsum
-- name    : Auto.aux_mainTwisted_jump_norm_le_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:04.685418+00:00
-- url     : https://prove2.me/theorems/bfa375e3-326d-46f5-95ab-c80484c09d88
-- title:
--   Auto: aux main Twisted jump norm le tsum
-- statement:
--   The Auto construction uses the aux main Twisted jump norm le tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11638-L11714
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L11638-L11714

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

theorem Auto.aux_mainTwisted_jump_norm_le_tsum {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (phi : ℝ → ℝ) (phiJ : ℕ → ℝ → ℝ)
    (hphi : MemLp phi 2 volume) (hphiJ : ∀ q, MemLp (phiJ q) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm
      (phi - ∑ q ∈ Finset.range N, phiJ q) 2 volume) atTop (nhds 0))
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    eLpNorm
      (fun x ↦ twistedAverageAtScale s phi (fun i y ↦ f i y) x -
        twistedAverageAtScale r phi (fun i y ↦ f i y) x)
      2 volume ≤
      ∑' q, eLpNorm
        (fun x ↦ twistedAverageAtScale s (phiJ q) (fun i y ↦ f i y) x -
          twistedAverageAtScale r (phiJ q) (fun i y ↦ f i y) x)
        2 volume := by sorry
