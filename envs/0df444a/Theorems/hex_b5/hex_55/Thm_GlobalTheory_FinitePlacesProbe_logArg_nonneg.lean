-- Prove2me | Theorems.hex_b5.hex_55.Thm_GlobalTheory_FinitePlacesProbe_logArg_nonneg
-- name    : GlobalTheory.FinitePlacesProbe.logArg_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:16:40.183692+00:00
-- url     : https://prove2.me/theorems/b555bbb0-4878-5d9a-b20f-ec7d3c3994d0
-- title:
--   Finite Places Probe: log Arg nonneg
-- statement:
--   The Finite Places Probe construction uses the log Arg nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SigmaMonoInConstant.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SigmaMonoInConstant.lean#L21-L29

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
import Definitions.hex_ef.hex_6c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SigmaMonoInConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FinitePlacesProbe
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}

theorem GlobalTheory.FinitePlacesProbe.logArg_nonneg (O : FunData K Df) {b : ℝ} (hb : 1 ≤ b) :
    0 ≤ Real.log (b * O.nr * O.g1 * O.g2 * O.pd * O.pd' * |(O.dE : ℝ)|) := by sorry
