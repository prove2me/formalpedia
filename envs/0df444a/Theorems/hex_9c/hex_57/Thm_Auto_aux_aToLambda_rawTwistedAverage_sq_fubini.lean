-- Prove2me | Theorems.hex_9c.hex_57.Thm_Auto_aux_aToLambda_rawTwistedAverage_sq_fubini
-- name    : Auto.aux_aToLambda.rawTwistedAverage_sq_fubini
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:44:21.462533+00:00
-- url     : https://prove2.me/theorems/9c575a4e-ad28-4400-8ffb-0acd532c9a39
-- title:
--   aux a To Lambda: raw Twisted Average sq fubini
-- statement:
--   The aux a To Lambda construction uses the raw Twisted Average sq fubini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L537-L575
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L537-L575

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

theorem Auto.aux_aToLambda.rawTwistedAverage_sq_fubini {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    Integrable (fun x => rawTwistedAverage phi f x ^ 2) ∧
      (∫ x, rawTwistedAverage phi f x ^ 2) =
        ∫ q, rawTwistedSquareIntegrand phi f q := by sorry
