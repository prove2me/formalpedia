-- Prove2me | Theorems.hex_c2.hex_83.Thm_GlobalTheory_GaussLine_heisFun_apply
-- name    : GlobalTheory.GaussLine.heisFun_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:33.910341+00:00
-- url     : https://prove2.me/theorems/c28374ad-885c-5037-b44c-e7a96b59a026
-- title:
--   Gauss Line: heis Fun apply
-- statement:
--   The Gauss Line construction uses the heis Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairInfApply.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairInfApply.lean#L30-L31

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaussLine
open Complex NumberField
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.GaussLine.heisFun_apply {V : Type} [AddCommGroup V] [Module ℝ V] (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (p q : V) (f : V → ℂ) (x : V) :
    heisFun β p q f x = Complex.exp (-(2 * Real.pi * Complex.I) * ((β x q + β p q / 2 : ℝ) : ℂ)) * f (x + p) := by sorry
