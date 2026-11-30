-- Prove2me | Theorems.hex_a1.hex_36.Thm_GlobalTheory_JointHarm_ListShape_posFn_cast
-- name    : GlobalTheory.JointHarm.ListShape.posFn_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:38.937592+00:00
-- url     : https://prove2.me/theorems/a1368b3e-cadf-5da2-ae8e-3918b8b8d83a
-- title:
--   List Shape: pos Fn cast
-- statement:
--   The List Shape construction uses the pos Fn cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FnShapeOfJointShape.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FnShapeOfJointShape.lean#L40-L44

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.ListShape

theorem GlobalTheory.JointHarm.ListShape.posFn_cast {x : List ℤ} (hx : ∀ v ∈ x, 0 < v) {i : ℕ} (hi : i < x.length) :
    (posFn x i : ℚ) = (x[i] : ℤ) := by sorry
