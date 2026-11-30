-- Prove2me | Theorems.hex_6f.hex_5c.Thm_GlobalTheory_SimSign_extZero_apply_not
-- name    : GlobalTheory.SimSign.extZero_apply_not
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:27:39.713573+00:00
-- url     : https://prove2.me/theorems/6f5cfa27-8056-52a2-93b9-847a678b5deb
-- title:
--   Sim Sign: ext Zero apply not
-- statement:
--   The Sim Sign construction uses the ext Zero apply not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HopfOrderScalarExtension.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HopfOrderScalarExtension.lean#L23-L24

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
import Definitions.hex_5a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeCardOfVanish
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HopfOrderScalarExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKTrip GlobalTheory.HTBetti GlobalTheory.Kg
open scoped TensorProduct Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SimSign
open Matrix
variable {n : ℕ}

theorem GlobalTheory.SimSign.extZero_apply_not (s : Fin n → Prop) [DecidablePred s] (w : {i // s i} → ℂ) {i : Fin n} (hi : ¬ s i) :
    extZero s w i = 0 := by sorry
