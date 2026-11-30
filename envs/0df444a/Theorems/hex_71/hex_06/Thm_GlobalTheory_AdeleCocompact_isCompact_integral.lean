-- Prove2me | Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
-- name    : GlobalTheory.AdeleCocompact.isCompact_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:24:29.853899+00:00
-- url     : https://prove2.me/theorems/7106be30-bf99-5662-9989-b8ef387c001a
-- title:
--   Adele Cocompact: is Compact integral
-- statement:
--   The Adele Cocompact construction uses the is Compact integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCompactAdeleRingModNumberField.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCompactAdeleRingModNumberField.lean#L65-L73

import Mathlib
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.AdeleCocompact
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.AdeleCocompact.isCompact_integral :
    IsCompact {a : FiniteAdeleRing (𝓞 F) F | ∀ v, a v ∈ v.adicCompletionIntegers F} := by sorry
