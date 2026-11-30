-- Prove2me | Theorems.hex_a0.hex_be.Thm_GlobalTheory_SignRenumber_stdSign_comp
-- name    : GlobalTheory.SignRenumber.stdSign_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:57:59.633559+00:00
-- url     : https://prove2.me/theorems/a0bed1b1-0d08-5b1a-9fbb-1a8fd63ede34
-- title:
--   Sign Renumber: std Sign comp
-- statement:
--   The Sign Renumber construction uses the std Sign comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L111-L115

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

theorem GlobalTheory.SignRenumber.stdSign_comp {n : ℕ} (ε : Fin n → Bool) (s : Equiv.Perm (Fin n)) :
    stdSign (ε ∘ s) = stdSign ε := by sorry
