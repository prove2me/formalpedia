-- Prove2me | Theorems.hex_86.hex_f8.Thm_Auto_cauchySchwarzLift_reduction_eq
-- name    : Auto.cauchySchwarzLift_reduction_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:04.488926+00:00
-- url     : https://prove2.me/theorems/86f8c11d-3949-5f9d-960c-4acfc1cf523c
-- title:
--   Auto: cauchy Schwarz Lift reduction eq
-- statement:
--   The Auto construction uses the cauchy Schwarz Lift reduction eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L577-L590
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L577-L590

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

theorem Auto.cauchySchwarzLift_reduction_eq {n : ℕ} (D : ReductionData)
    (h : ℕ) (J : ℕ) :
    (fun y => ∑ j ∈ Finset.range J,
      reductionMajorantKernel n D h (j : ℤ) y) =
      cauchySchwarzLift
        (fun l : Fin J => aux_liftPlaneKernel (reductionNKernel n D h (l.1 : ℤ)))
        (fun l : Fin J => reductionSigma D h (l.1 : ℤ)) := by sorry
