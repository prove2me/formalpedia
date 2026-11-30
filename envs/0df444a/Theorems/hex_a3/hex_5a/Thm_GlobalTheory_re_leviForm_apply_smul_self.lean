-- Prove2me | Theorems.hex_a3.hex_5a.Thm_GlobalTheory_re_leviForm_apply_smul_self
-- name    : GlobalTheory.re_leviForm_apply_smul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:38.497796+00:00
-- url     : https://prove2.me/theorems/a35ad7be-c5da-52bd-bf09-5b1252cf04f5
-- title:
--   Global Theory: re levi Form apply smul self
-- statement:
--   The Global Theory construction uses the re levi Form apply smul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubharmonicLogConvexityQuotient.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubharmonicLogConvexityQuotient.lean#L8-L14

import Mathlib
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_5f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open Complex Filter Topology ComplexConjugate
open GlobalTheory

theorem GlobalTheory.re_leviForm_apply_smul_self (u : ℂ → ℝ) (z a : ℂ) :
    (leviForm u z a a).re = Complex.normSq a * (leviForm u z 1 1).re := by sorry
