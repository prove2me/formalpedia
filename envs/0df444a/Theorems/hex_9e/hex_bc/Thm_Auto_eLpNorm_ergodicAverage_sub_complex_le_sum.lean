-- Prove2me | Theorems.hex_9e.hex_bc.Thm_Auto_eLpNorm_ergodicAverage_sub_complex_le_sum
-- name    : Auto.eLpNorm_ergodicAverage_sub_complex_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:10.733287+00:00
-- url     : https://prove2.me/theorems/9ebc23fc-463a-5f44-b89d-bcfe0ad18809
-- title:
--   Auto: e Lp Norm ergodic Average sub complex le sum
-- statement:
--   Complex multiple ergodic jumps are bounded by the sum of their real/imaginary
--   component jumps. This is the finite expansion responsible for the `2 ^ n` loss before
--   squaring in the complexification step.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2463-L2507
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/RealToErgodic.lean#L2463-L2507

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.eLpNorm_ergodicAverage_sub_complex_le_sum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (S : aux_ErgodicSystem X μ n)
    (N M : ℕ) (f : Fin n → X → ℂ)
    (hmem : ∀ ε : Fin n → Fin 2,
      MemLp (fun x ↦ aux_realErgodicAverage S N (complexComponent ε f) x -
        aux_realErgodicAverage S M (complexComponent ε f) x) 2 μ) :
    eLpNorm (fun x ↦ ergodicAverage S N f x - ergodicAverage S M f x) 2 μ ≤
      ∑ ε : Fin n → Fin 2, eLpNorm
        (fun x ↦ aux_realErgodicAverage S N (complexComponent ε f) x -
          aux_realErgodicAverage S M (complexComponent ε f) x) 2 μ := by sorry
