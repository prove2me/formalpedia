-- Prove2me | Theorems.hex_a1.hex_3c.Thm_GlobalTheory_SignRenumber_signKey_lt_iff_of_eq
-- name    : GlobalTheory.SignRenumber.signKey_lt_iff_of_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:54.607+00:00
-- url     : https://prove2.me/theorems/a13cecfa-5cab-50eb-812b-2533105c563e
-- title:
--   Sign Renumber: sign Key lt iff of eq
-- statement:
--   The Sign Renumber construction uses the sign Key lt iff of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L19-L23

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignKeyTrueLtFalse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SignRenumber

theorem GlobalTheory.SignRenumber.signKey_lt_iff_of_eq {n : ℕ} (ε : Fin n → Bool) {a b : Fin n} (h : ε a = ε b) :
    signKey ε a < signKey ε b ↔ a < b := by sorry
