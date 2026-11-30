-- Prove2me | Theorems.hex_71.hex_9d.Thm_GlobalTheory_ThetaUnfold_continuous_vecMul
-- name    : GlobalTheory.ThetaUnfold.continuous_vecMul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:11.867808+00:00
-- url     : https://prove2.me/theorems/719de819-00a7-5eea-ae46-d5f13b7f94c2
-- title:
--   Theta Unfold: continuous vec Mul
-- statement:
--   The Theta Unfold construction uses the continuous vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L224-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L224-L225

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

theorem GlobalTheory.ThetaUnfold.continuous_vecMul (y : Fin a → Ad E) : Continuous fun g : GA E a => y ᵥ* g.val := by sorry
