-- Prove2me | Theorems.hex_57.hex_b5.Thm_Auto_aux_phiJ_q_complex_sq
-- name    : Auto.aux_phiJ_q_complex_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:46:42.574238+00:00
-- url     : https://prove2.me/theorems/57b56058-4dc7-514d-a9a7-b896d76af45d
-- title:
--   Auto: aux phi J q complex sq
-- statement:
--   The Auto construction uses the aux phi J q complex sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2129-L2135
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2129-L2135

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

theorem Auto.aux_phiJ_q_complex_sq (theta p q : ℝ → ℝ)
    (hq : ∀ x, q x = √(2 * theta x ^ 2 - p x))
    (hrad : ∀ x, 0 ≤ 2 * theta x ^ 2 - p x) (x : ℝ) :
    (q x : ℂ) ^ 2 = 2 * (theta x : ℂ) ^ 2 - (p x : ℂ) := by sorry
