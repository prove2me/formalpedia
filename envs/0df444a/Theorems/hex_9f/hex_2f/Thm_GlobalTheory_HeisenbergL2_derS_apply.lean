-- Prove2me | Theorems.hex_9f.hex_2f.Thm_GlobalTheory_HeisenbergL2_derS_apply
-- name    : GlobalTheory.HeisenbergL2.derS_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:13.752969+00:00
-- url     : https://prove2.me/theorems/9f2f62c2-6b21-5919-bbe1-a23469ca8583
-- title:
--   Heisenberg L2: der S apply
-- statement:
--   The Heisenberg L2 construction uses the der S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergEquivariantIsometry.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergEquivariantIsometry.lean#L34-L40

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

theorem GlobalTheory.HeisenbergL2.derS_apply (a : V) (L : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) (x : V) :
    derS a L f x = fderiv ℝ f x a - 2 * Real.pi * Complex.I * ((L x : ℝ) : ℂ) * f x := by sorry
