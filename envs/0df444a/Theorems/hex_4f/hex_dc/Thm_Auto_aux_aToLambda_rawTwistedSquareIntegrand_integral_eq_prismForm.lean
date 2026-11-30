-- Prove2me | Theorems.hex_4f.hex_dc.Thm_Auto_aux_aToLambda_rawTwistedSquareIntegrand_integral_eq_prismForm
-- name    : Auto.aux_aToLambda.rawTwistedSquareIntegrand_integral_eq_prismForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:45:27.933906+00:00
-- url     : https://prove2.me/theorems/4fdcea12-4e2d-5faa-9f19-726f09266d31
-- title:
--   aux a To Lambda: raw Twisted Square Integrand integral eq prism Form
-- statement:
--   The aux a To Lambda construction uses the raw Twisted Square Integrand integral eq prism Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L588-L646
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L588-L646

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.rawTwistedSquareIntegrand_integral_eq_prismForm {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    (∫ q, rawTwistedSquareIntegrand phi f q) =
      prismForm (d + 1) 1 (by omega) (by omega)
        (fun y => phi (y.1 0) * phi (y.2 0))
        (fun i x => transformedFunctions f i x) := by sorry
