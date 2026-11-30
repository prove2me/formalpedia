-- Prove2me | Theorems.hex_95.hex_2b.Thm_GlobalTheory_UnitaryTheta_GaussPhase_ex_pow
-- name    : GlobalTheory.UnitaryTheta.GaussPhase.ex_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:16:51.977441+00:00
-- url     : https://prove2.me/theorems/952b1c24-746c-54f4-929f-2bd462296931
-- title:
--   Gauss Phase: ex pow
-- statement:
--   The Gauss Phase construction uses the ex pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryFiniteGaussSumPhaseRootOfUnity.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryFiniteGaussSumPhaseRootOfUnity.lean#L34-L35

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsZeroOrPosMulRootOfUnityFiniteGaussSum
import Definitions.hex_72.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryFiniteGaussSumPhaseRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.UnitaryTheta GlobalTheory.UnitaryTheta.GaussPhase

theorem GlobalTheory.UnitaryTheta.GaussPhase.ex_pow (t : ℝ) (k : ℕ) : ex t ^ k = ex (k * t) := by sorry
