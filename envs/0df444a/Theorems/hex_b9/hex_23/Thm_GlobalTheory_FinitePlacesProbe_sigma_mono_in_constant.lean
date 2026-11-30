-- Prove2me | Theorems.hex_b9.hex_23.Thm_GlobalTheory_FinitePlacesProbe_sigma_mono_in_constant
-- name    : GlobalTheory.FinitePlacesProbe.sigma_mono_in_constant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:34.019554+00:00
-- url     : https://prove2.me/theorems/b9239508-e661-57b2-bad7-4c5eef80f580
-- title:
--   Finite Places Probe: sigma mono in constant
-- statement:
--   The Finite Places Probe construction uses the sigma mono in constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SigmaMonoInConstant.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/SigmaMonoInConstant.lean#L31-L41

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

theorem GlobalTheory.FinitePlacesProbe.sigma_mono_in_constant (O : FunData K Df) {C C' b : ℝ} (h : C ≤ C') (hb : 1 ≤ b) : O.Sig0 C b ≤ O.Sig0 C' b := by sorry
