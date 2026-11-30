-- Prove2me | Theorems.hex_bd.hex_21.Thm_GlobalTheory_SignRenumber_val_eq_rank
-- name    : GlobalTheory.SignRenumber.val_eq_rank
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:18:57.529409+00:00
-- url     : https://prove2.me/theorems/bd21d374-555c-55a5-bd39-68baa34a2793
-- title:
--   Sign Renumber: val eq rank
-- statement:
--   The Sign Renumber construction uses the val eq rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L36-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SignKeyTrueLtFalse.lean#L36-L63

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

theorem GlobalTheory.SignRenumber.val_eq_rank {n : ℕ} (κ : Fin n → ℕ) (hκ : Function.Injective κ) (f : Equiv.Perm (Fin n))
    (hf : ∀ a b, κ a < κ b → f a < f b) (a : Fin n) :
    (f a).val = (univ.filter (fun b => κ b < κ a)).card := by sorry
