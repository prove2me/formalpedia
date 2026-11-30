-- Prove2me | Theorems.hex_4c.hex_bc.Thm_Auto_aux_smoothing_interp_l1_bound_linf_tendsto
-- name    : Auto.aux_smoothing_interp_l1_bound_linf_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:02:05.06082+00:00
-- url     : https://prove2.me/theorems/4cbc69d4-3ecf-50ee-9f3b-9b712daf3c21
-- title:
--   Auto: aux smoothing interp l1 bound linf tendsto
-- statement:
--   The Auto construction uses the aux smoothing interp l1 bound linf tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1557-L1584
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1557-L1584

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_smoothing_interp_l1_bound_linf_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (e : ι → ℝ → ℝ) (A : ℝ≥0∞)
    (hAfin : A ≠ ∞)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (e i))
    (hOne : ∀ᶠ i in l, eLpNorm (e i) 1 volume ≤ A)
    (hTop : Tendsto (fun i => eLpNorm (e i) ∞ volume) l (nhds 0)) :
    Tendsto (fun i => eLpNorm (e i) 2 volume) l (nhds 0) := by sorry
