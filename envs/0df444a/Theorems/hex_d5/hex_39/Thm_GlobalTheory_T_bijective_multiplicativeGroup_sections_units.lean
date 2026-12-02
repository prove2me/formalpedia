-- Prove2me | Theorems.hex_d5.hex_39.Thm_GlobalTheory_T_bijective_multiplicativeGroup_sections_units
-- name    : GlobalTheory.T.bijective_multiplicativeGroup_sections_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T13:59:03.097172+00:00
-- url     : https://prove2.me/theorems/d539d72c-1f9a-5b3e-abcb-fc9071c16ee5
-- title:
--   T: bijective multiplicative Group sections units
-- statement:
--   The T construction uses the bijective multiplicative Group sections units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveMultiplicativeGroupSectionsUnitsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveMultiplicativeGroupSectionsUnitsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_6a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bijective_multiplicativeGroup_sections_units : ∀ U : Scheme.{0}, Function.Bijective (ofRings.sec unitsF U) := by sorry
