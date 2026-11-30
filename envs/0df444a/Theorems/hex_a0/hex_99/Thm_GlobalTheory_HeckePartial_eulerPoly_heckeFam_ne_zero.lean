-- Prove2me | Theorems.hex_a0.hex_99.Thm_GlobalTheory_HeckePartial_eulerPoly_heckeFam_ne_zero
-- name    : GlobalTheory.HeckePartial.eulerPoly_heckeFam_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:36:14.246205+00:00
-- url     : https://prove2.me/theorems/a099ddaf-eab7-594f-bc90-325eaee1bdd5
-- title:
--   Hecke Partial: euler Poly hecke Fam ne zero
-- statement:
--   The Hecke Partial construction uses the euler Poly hecke Fam ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HeckeLPartialContinuationHolds.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HeckeLPartialContinuationHolds.lean#L35-L38

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DedekindZetaEulerProductMulSubOneEntireNeZero
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar)
open GlobalTheory.LFun GlobalTheory.HeckeOne
open GlobalTheory.CMVal (eulerFactor IsHeckeL)
open GlobalTheory GlobalTheory.HeckePartial
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HeckePartial.eulerPoly_heckeFam_ne_zero {χ : HChar K} (hu : χ.IsUnitary) (w : HeightOneSpectrum (𝓞 K)) {s : ℂ}
    (hs : 0 < s.re) : eulerPoly (heckeFam χ w) (npow w (-s)) ≠ 0 := by sorry
