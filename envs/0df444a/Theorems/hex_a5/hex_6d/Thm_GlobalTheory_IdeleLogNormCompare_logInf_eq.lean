-- Prove2me | Theorems.hex_a5.hex_6d.Thm_GlobalTheory_IdeleLogNormCompare_logInf_eq
-- name    : GlobalTheory.IdeleLogNormCompare.logInf_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:05:32.495136+00:00
-- url     : https://prove2.me/theorems/a56d3c0e-4cae-5d3a-a6f8-61f1b3cb37d1
-- title:
--   Idele Log Norm Compare: log Inf eq
-- statement:
--   The Idele Log Norm Compare construction uses the log Inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdeleLogAbsoluteValueEqLogIdeleModule.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdeleLogAbsoluteValueEqLogIdeleModule.lean#L19-L26

import Mathlib
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_cd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleLogAbsoluteValueEqLogIdeleModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IdeleLogNormCompare
open GroundTheory.Global GroundTheory.Global.IdeleGroup GlobalTheory.Mem.Chr.CharModel
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.IdeleLogNormCompare.logInf_eq (d : (AdeleRing (𝓞 E) E)ˣ) :
    logInf E (infPart E d) = Real.log (infiniteModule d) := by sorry
