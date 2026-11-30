-- Prove2me | Theorems.hex_76.hex_72.Thm_GlobalTheory_T_isCompact_integralUnitaryPointsAtPlace
-- name    : GlobalTheory.T.isCompact_integralUnitaryPointsAtPlace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:13.422619+00:00
-- url     : https://prove2.me/theorems/7672d4c3-a4f7-5e44-a99e-a282b938ad2f
-- title:
--   T: is Compact integral Unitary Points At Place
-- statement:
--   The T construction uses the is Compact integral Unitary Points At Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactIntegralUnitaryPointsAtPlaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactIntegralUnitaryPointsAtPlaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlace
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_integralUnitaryPointsAtPlace : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p), IsCompact (IntV G v) := by sorry
