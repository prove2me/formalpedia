-- Prove2me | Theorems.hex_b4.hex_ff.Thm_GlobalTheory_JointHarm_ListShape_negFn_antitone
-- name    : GlobalTheory.JointHarm.ListShape.negFn_antitone
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:16:35.674838+00:00
-- url     : https://prove2.me/theorems/b4ffdbf9-eca5-506e-9a03-d2b06fc83a8e
-- title:
--   List Shape: neg Fn antitone
-- statement:
--   The List Shape construction uses the neg Fn antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FnShapeOfJointShape.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FnShapeOfJointShape.lean#L34-L38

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

theorem GlobalTheory.JointHarm.ListShape.negFn_antitone {y : List ℤ} (h : y.Pairwise (· ≥ ·)) : Antitone (negFn y) := by sorry
