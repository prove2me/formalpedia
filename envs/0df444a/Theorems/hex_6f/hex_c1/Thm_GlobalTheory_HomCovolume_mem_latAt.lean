-- Prove2me | Theorems.hex_6f.hex_c1.Thm_GlobalTheory_HomCovolume_mem_latAt
-- name    : GlobalTheory.HomCovolume.mem_latAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:45:10.426554+00:00
-- url     : https://prove2.me/theorems/6fc1b7ac-2d77-5b57-9517-3513dc00a7fe
-- title:
--   Hom Covolume: mem lat At
-- statement:
--   The Hom Covolume construction uses the mem lat At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L481-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L481-L507

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HomCovolume.mem_latAt {j : ℕ} (Λ : Submodule (𝓞 E) (Fin j → E)) (g : MatInf E j) (z : VecInf E j) :
    z ∈ latAt E j Λ g ↔ ∃ y ∈ Λ, ∀ w, z w = (Matrix.of (g w))⁻¹ *ᵥ fun a => w.embedding (y a) := by sorry
