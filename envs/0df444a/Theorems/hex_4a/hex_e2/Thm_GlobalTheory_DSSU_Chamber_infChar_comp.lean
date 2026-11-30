-- Prove2me | Theorems.hex_4a.hex_e2.Thm_GlobalTheory_DSSU_Chamber_infChar_comp
-- name    : GlobalTheory.DSSU.Chamber.infChar_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:43:29.822649+00:00
-- url     : https://prove2.me/theorems/4ae2125c-20bc-5f9b-80de-6611739dbd6e
-- title:
--   Chamber: inf Char comp
-- statement:
--   The Chamber construction uses the inf Char comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraPermute.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraPermute.lean#L56-L60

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

theorem GlobalTheory.DSSU.Chamber.infChar_comp (ε : Fin n → Bool) (χ : Fin n → ℂ) (s : Equiv.Perm (Fin n)) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    HasInfChar ε (χ ∘ s) σ ↔ HasInfChar ε χ σ := by sorry
