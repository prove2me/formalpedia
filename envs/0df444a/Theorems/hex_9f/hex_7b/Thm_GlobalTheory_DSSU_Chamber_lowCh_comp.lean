-- Prove2me | Theorems.hex_9f.hex_7b.Thm_GlobalTheory_DSSU_Chamber_lowCh_comp
-- name    : GlobalTheory.DSSU.Chamber.lowCh_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:16.249248+00:00
-- url     : https://prove2.me/theorems/9f7b7336-9058-54ca-9b1d-857afa8c16af
-- title:
--   Chamber: low Ch comp
-- statement:
--   The Chamber construction uses the low Ch comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraPermute.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraPermute.lean#L36-L54

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_7c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntIrrPerm
import Definitions.hex_f0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShiftStatement
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraPermute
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
noncomputable section
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.Chamber
variable {n : ℕ}

theorem GlobalTheory.DSSU.Chamber.lowCh_comp (ε : Fin n → Bool) {lam : Fin n → ℝ} {s : Equiv.Perm (Fin n)} (hanti : StrictAnti (lam ∘ s)) :
    lowCh ε lam ∘ s = lowK (ε ∘ s) (lam ∘ s) := by sorry
