-- Prove2me | Theorems.hex_d3.hex_1f.Thm_Auto_integralFctKernelAtScale_triple_integrable
-- name    : Auto.integralFctKernelAtScale_triple_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:02:29.635153+00:00
-- url     : https://prove2.me/theorems/d31f4b6f-c5a0-5626-b023-2fa5000035b4
-- title:
--   Auto: integral Fct Kernel At Scale triple integrable
-- statement:
--   Joint integrability of the scale parameter and spatial variables for the
--   expanded `integralFctKernel` at a positive scale.  This is the Fubini input for
--   parameterized Brascamp--Lieb forms.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1612-L1618
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L1612-L1618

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

theorem Auto.integralFctKernelAtScale_triple_integrable
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 0) *
        aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 1) * q.1⁻¹ : ℂ))
      ((volume.restrict (Set.Icc 1 2)).prod volume) := by sorry
