-- Prove2me | Theorems.hex_c3.hex_26.Thm_GlobalTheory_ThetaUnfold_countable_range_ratGL
-- name    : GlobalTheory.ThetaUnfold.countable_range_ratGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:34:01.52662+00:00
-- url     : https://prove2.me/theorems/c326c8e1-8e14-5958-ae94-4ebc6e7f5e27
-- title:
--   Theta Unfold: countable range rat GL
-- statement:
--   The Theta Unfold construction uses the countable range rat GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsFundamentalDomainIUnion.lean#L153-L157

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.ThetaUnfold.countable_range_ratGL : Countable (ratGL E a).range := by sorry
