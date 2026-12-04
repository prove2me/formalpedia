-- Prove2me | Theorems.hex_7c.hex_cc.Thm_GlobalTheory_CobLog_map_inR
-- name    : GlobalTheory.CobLog.map_inR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:48:32.184914+00:00
-- url     : https://prove2.me/theorems/7cccf3dc-5694-5c82-bc0a-163cd26dab83
-- title:
--   Cob Log: map in R
-- statement:
--   The Cob Log construction uses the map in R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Cob1FormalLogMapMemKer.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Cob1FormalLogMapMemKer.lean#L30-L33

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalLogCoeffMemOfSubOneMemDpStatement
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Cob1FormalLogMapMemKer
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
  GlobalTheory.FormalCalc
open GlobalTheory GlobalTheory.CobLog
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

theorem GlobalTheory.CobLog.map_inR (φ : R →+* S) (f : MvPowerSeries (Fin d) R) : map φ (inR f) = inR (map φ f) := by sorry
