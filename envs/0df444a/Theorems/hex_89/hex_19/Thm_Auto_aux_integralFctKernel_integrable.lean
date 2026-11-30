-- Prove2me | Theorems.hex_89.hex_19.Thm_Auto_aux_integralFctKernel_integrable
-- name    : Auto.aux_integralFctKernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:59:48.677022+00:00
-- url     : https://prove2.me/theorems/8919f568-c700-5f22-a468-cdac66a5ed0b
-- title:
--   Auto: aux integral Fct Kernel integrable
-- statement:
--   The Auto construction uses the aux integral Fct Kernel integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1795-L1818
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1795-L1818

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u

theorem Auto.aux_integralFctKernel_integrable (psi : SchwartzMap ℝ ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin 2) =>
      (integralFctKernel (fun x => psi x) u : ℂ)) := by sorry
