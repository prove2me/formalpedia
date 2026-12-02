-- Prove2me | Theorems.hex_51.hex_be.Thm_GlobalTheory_isAlgClosed_fractionRing_of_AIC
-- name    : GlobalTheory.isAlgClosed_fractionRing_of_AIC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:38:02.400644+00:00
-- url     : https://prove2.me/theorems/51be5c0d-1556-59c4-a784-5d1de8d326d3
-- title:
--   Global Theory: is Alg Closed fraction Ring of AIC
-- statement:
--   The Global Theory construction uses the is Alg Closed fraction Ring of AIC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo.lean#L10-L17

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRing
import Definitions.hex_53.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgClosedFractionRingOfMonicPolynomialsHaveRoo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory
open Polynomial

theorem GlobalTheory.isAlgClosed_fractionRing_of_AIC : ∀ (A : Type) [CommRing A] [IsDomain A], AIC A → IsAlgClosed (FractionRing A) := by sorry
