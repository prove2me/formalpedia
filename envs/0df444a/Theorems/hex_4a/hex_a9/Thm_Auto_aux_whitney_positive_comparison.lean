-- Prove2me | Theorems.hex_4a.hex_a9.Thm_Auto_aux_whitney_positive_comparison
-- name    : Auto.aux_whitney_positive_comparison
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:52.708511+00:00
-- url     : https://prove2.me/theorems/4aa98614-9d3a-54ef-b4ea-45f1ed69a52d
-- title:
--   Auto: aux whitney positive comparison
-- statement:
--   The Auto construction uses the aux whitney positive comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5118-L5162
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5118-L5162

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_positive_comparison {n : ℕ} (hn : 2 ≤ n)
    (K : ℤ → RealPlane → ℝ) (p : ℤ → ℝ → ℝ)
    (hKmem : ∀ j, MemW0 (K j))
    (hpmem : ∀ j, MemW0 (p j))
    (hKpos : ∀ j g, aux_bounded g → 0 ≤ ∫ v : RealPlane,
      g v.1 * g v.2 * K j v) :
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => aux_liftPlaneKernel (K j)) ≤
    kernelSequenceSeminorm n 1 (by omega) (by omega)
      (fun j => aux_liftPlaneKernel (fun v => K j v + tensorSquare (p j) v)) := by sorry
