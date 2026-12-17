-- Prove2me | Theorems.hex_69.hex_8d.Thm_GlobalTheory_perfectField_fractionRing_zmod
-- name    : GlobalTheory.perfectField_fractionRing_zmod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:52:00.180483+00:00
-- url     : https://prove2.me/theorems/698ddeee-fecb-52b1-8827-17ac34e1c377
-- title:
--   Global Theory: perfect Field fraction Ring zmod
-- statement:
--   The Global Theory construction uses the perfect Field fraction Ring zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingEssFiniteTypeInt.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingEssFiniteTypeInt.lean#L8-L10

import Mathlib
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingOfEssFiniteTypeStatement
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionTensorQuotientRingEquivStatement
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeInt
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

theorem GlobalTheory.perfectField_fractionRing_zmod (p : ℕ) [Fact p.Prime] :
    PerfectField (FractionRing (ZMod p)) := by sorry
