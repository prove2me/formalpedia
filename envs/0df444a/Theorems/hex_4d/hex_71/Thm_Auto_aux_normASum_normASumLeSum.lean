-- Prove2me | Theorems.hex_4d.hex_71.Thm_Auto_aux_normASum_normASumLeSum
-- name    : Auto.aux_normASum_normASumLeSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:41.603596+00:00
-- url     : https://prove2.me/theorems/4d714bf9-85f5-5d44-ab77-ae68dd1393bb
-- title:
--   Auto: aux norm ASum norm ASum Le Sum
-- statement:
--   The Auto construction uses the aux norm ASum norm ASum Le Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L595-L700
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L595-L700

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_normASum_normASumLeSum {n : ℕ} (hn : 2 ≤ n) (phi : ℝ → ℝ)
    (phiJ : ℕ → ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (hphi : MemLp phi 2 volume) (hphiJ : ∀ j, MemLp (phiJ j) 2 volume)
    (hconv : Tendsto (fun N ↦ eLpNorm
      (phi - ∑ j ∈ Finset.range N, phiJ j) 2 volume) atTop (nhds 0)) :
    eLpNorm (twistedAverage phi (fun i x ↦ f i x)) 2 volume ≤
      ∑' j, eLpNorm (twistedAverage (phiJ j) (fun i x ↦ f i x)) 2 volume := by sorry
