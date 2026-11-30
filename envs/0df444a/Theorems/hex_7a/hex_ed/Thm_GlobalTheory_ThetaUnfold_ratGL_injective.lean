-- Prove2me | Theorems.hex_7a.hex_ed.Thm_GlobalTheory_ThetaUnfold_ratGL_injective
-- name    : GlobalTheory.ThetaUnfold.ratGL_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:08:24.617505+00:00
-- url     : https://prove2.me/theorems/7aed7928-8ba9-5df5-b9a5-bb172c387b95
-- title:
--   Theta Unfold: rat GL injective
-- statement:
--   The Theta Unfold construction uses the rat GL injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L148-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L148-L151

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Pointwise Matrix
open GlobalTheory GlobalTheory.ThetaUnfold
open GlobalTheory.CuspRep
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]

theorem GlobalTheory.ThetaUnfold.ratGL_injective : Function.Injective (ratGL E a) := by sorry
