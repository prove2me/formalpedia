-- Prove2me | Theorems.hex_da.hex_32.Thm_GlobalTheory_isReduced_of_isRegularRing
-- name    : GlobalTheory.isReduced_of_isRegularRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:51:08.658921+00:00
-- url     : https://prove2.me/theorems/da32fc57-aa74-5541-b3e4-12f749fd96e8
-- title:
--   Global Theory: is Reduced of is Regular Ring
-- statement:
--   The Global Theory construction uses the is Reduced of is Regular Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsReducedOfField.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsReducedOfField.lean#L9-L12

import Mathlib
import Definitions.hex_30.hex_2c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RegDom
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeInt
import Definitions.hex_9b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsReducedOfField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.isReduced_of_isRegularRing (R : Type) [CommRing R] [IsRegularRing R] : IsReduced R := by sorry
