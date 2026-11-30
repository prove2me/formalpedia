-- Prove2me | Theorems.hex_b7.hex_1e.Thm_GlobalTheory_DSSU_Chamber_blk_iff
-- name    : GlobalTheory.DSSU.Chamber.blk_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:15.409699+00:00
-- url     : https://prove2.me/theorems/b71effe4-7ca0-5852-a1e4-f7793d67c398
-- title:
--   Chamber: blk iff
-- statement:
--   The Chamber construction uses the blk iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraPermute.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraPermute.lean#L15-L22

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

theorem GlobalTheory.DSSU.Chamber.blk_iff {ε : Fin n → Bool} {lam : Fin n → ℝ} {s : Equiv.Perm (Fin n)}
    (hs : ∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) (hanti : StrictAnti (lam ∘ s))
    {x y : Fin n} (h : ε x = ε y) : lam y < lam x ↔ x < y := by sorry
