-- Prove2me | Theorems.hex_bc.hex_de.Thm_GlobalTheory_HeckePartial_IsHeckeL_ne_zero_of_one_le
-- name    : GlobalTheory.HeckePartial.IsHeckeL.ne_zero_of_one_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:35:00.85267+00:00
-- url     : https://prove2.me/theorems/bcde1aef-33a5-5143-86c3-688036bdaeee
-- title:
--   Is Hecke L: ne zero of one le
-- statement:
--   The Is Hecke L construction uses the ne zero of one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HeckeLPartialContinuationHolds.lean#L62-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HeckeLPartialContinuationHolds.lean#L62-L79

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

theorem GlobalTheory.HeckePartial.IsHeckeL.ne_zero_of_one_le {χ : HChar K} (hu : χ.IsUnitary) (hχ : ¬ ∃ t : ℝ, IsNormPow χ t) {Λ : ℂ → ℂ}
    (hΛ : IsHeckeL χ Λ) {s : ℂ} (hs : 1 ≤ s.re) : Λ s ≠ 0 := by sorry
