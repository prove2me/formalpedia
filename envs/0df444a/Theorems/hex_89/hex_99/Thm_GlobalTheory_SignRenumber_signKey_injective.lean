-- Prove2me | Theorems.hex_89.hex_99.Thm_GlobalTheory_SignRenumber_signKey_injective
-- name    : GlobalTheory.SignRenumber.signKey_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:53.675115+00:00
-- url     : https://prove2.me/theorems/8999b520-32a2-538b-a502-a31ef9aa800b
-- title:
--   Sign Renumber: sign Key injective
-- statement:
--   The Sign Renumber construction uses the sign Key injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L11-L17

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

theorem GlobalTheory.SignRenumber.signKey_injective {n : ℕ} (ε : Fin n → Bool) : Function.Injective (signKey ε) := by sorry
