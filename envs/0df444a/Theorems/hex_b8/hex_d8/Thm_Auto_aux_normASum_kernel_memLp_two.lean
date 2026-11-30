-- Prove2me | Theorems.hex_b8.hex_d8.Thm_Auto_aux_normASum_kernel_memLp_two
-- name    : Auto.aux_normASum_kernel_memLp_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:39:34.114132+00:00
-- url     : https://prove2.me/theorems/b8d871f7-54ca-5ac1-b4b5-a462588939e1
-- title:
--   Auto: aux norm ASum kernel mem Lp two
-- statement:
--   The Auto construction uses the aux norm ASum kernel mem Lp two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L198-L223
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L198-L223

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

theorem Auto.aux_normASum_kernel_memLp_two {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    MemLp (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦
      ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) 2 volume := by sorry
