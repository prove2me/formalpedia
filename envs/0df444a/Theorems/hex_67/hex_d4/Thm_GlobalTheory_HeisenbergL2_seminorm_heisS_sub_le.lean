-- Prove2me | Theorems.hex_67.hex_d4.Thm_GlobalTheory_HeisenbergL2_seminorm_heisS_sub_le
-- name    : GlobalTheory.HeisenbergL2.seminorm_heisS_sub_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:51.887237+00:00
-- url     : https://prove2.me/theorems/67d48f93-557e-5d86-ae99-44e317d69644
-- title:
--   Heisenberg L2: seminorm heis S sub le
-- statement:
--   The Heisenberg L2 construction uses the seminorm heis S sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergEquivariantIsometry.lean#L42-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergEquivariantIsometry.lean#L42-L89

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_6f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormTranslateSubLineDerivLe
import Definitions.hex_fd.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormLinearPhaseSecondOrderLe
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLe
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergEquivariantIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.HeisenbergL2
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.HeisenbergL2.seminorm_heisS_sub_le (a : V) (L : V →L[ℝ] ℝ) (c : ℝ) (f : 𝓢(V, ℂ)) (k n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1 →
      SchwartzMap.seminorm ℂ k n (heisS a L c t f - f - (t : ℂ) • derS a L f) ≤ C * t ^ 2 := by sorry
