-- Prove2me | Theorems.hex_78.hex_e8.Thm_Auto_aux_weightedCauchySchwarz
-- name    : Auto.aux_weightedCauchySchwarz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:40.163141+00:00
-- url     : https://prove2.me/theorems/78e8433b-b338-5aa3-a373-29e857dd2ca7
-- title:
--   Auto: aux weighted Cauchy Schwarz
-- statement:
--   Auxiliary weighted Cauchy--Schwarz estimate on an ordinary product measure.
--   Writing the weight as two square roots avoids introducing a separate weighted
--   measure in the singly-cancellative argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L138-L157
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L138-L157

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_weightedCauchySchwarz {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w A B : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hA : MemLp (fun x => Real.sqrt (w x) * A x) 2 μ)
    (hB : MemLp (fun x => Real.sqrt (w x) * B x) 2 μ) :
    |∫ x, w x * A x * B x ∂μ| ≤
      (∫ x, |Real.sqrt (w x) * A x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ x, |Real.sqrt (w x) * B x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by sorry
