-- Prove2me | Theorems.hex_60.hex_cf.Thm_GlobalTheory_CocycleCoboundaryNumerator_map_inverse_of_isUnit
-- name    : GlobalTheory.CocycleCoboundaryNumerator.map_inverse_of_isUnit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:05:57.172838+00:00
-- url     : https://prove2.me/theorems/60cfe56c-88d6-52b5-aef4-3fd83e9b5dbd
-- title:
--   Cocycle Coboundary Numerator: map inverse of is Unit
-- statement:
--   The Cocycle Coboundary Numerator construction uses the map inverse of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulEqZero.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowMulEqZero.lean#L48-L53

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_b0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CocycleCoboundaryNumerator

theorem GlobalTheory.CocycleCoboundaryNumerator.map_inverse_of_isUnit {E E' : Type} [CommRing E] [CommRing E'] (θ : E →+* E') {x : E}
    (hx : IsUnit x) : Ring.inverse (θ x) = θ (Ring.inverse x) := by sorry
