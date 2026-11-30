-- Prove2me | Theorems.hex_c0.hex_a7.Thm_Auto_aux_caseOne_u0_real_integrand_integrable
-- name    : Auto.aux_caseOne_u0_real_integrand_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:47:06.516167+00:00
-- url     : https://prove2.me/theorems/c0a7a3da-598b-5312-9aec-6cdc98144f9a
-- title:
--   Auto: aux case One u0 real integrand integrable
-- statement:
--   The Auto construction uses the aux case One u0 real integrand integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4617-L4748
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4617-L4748

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_u0_real_integrand_integrable
    (w0 w1 lambda t0 t1 : ℝ) (hlambda : 0 < lambda)
    (ht0 : 0 < t0) (ht1 : 0 < t1) :
    Integrable (fun p : ℝ =>
      min 1 (lambda⁻¹ * |p|) *
        (scaledBracketBumpReal 2 lambda w0 +
          scaledBracketBumpReal 2 lambda (w0 + p)) *
        scaledBracketBumpReal 2 t0 (-w1 - p) *
        scaledBracketBumpReal 2 t1 (w1 - p)) := by sorry
