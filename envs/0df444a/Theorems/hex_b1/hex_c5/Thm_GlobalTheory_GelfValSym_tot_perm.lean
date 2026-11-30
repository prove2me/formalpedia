-- Prove2me | Theorems.hex_b1.hex_c5.Thm_GlobalTheory_GelfValSym_tot_perm
-- name    : GlobalTheory.GelfValSym.tot_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:48.212337+00:00
-- url     : https://prove2.me/theorems/b1c5b3fb-5949-5df8-b95b-84706094d821
-- title:
--   Gelf Val Sym: tot perm
-- statement:
--   The Gelf Val Sym construction uses the tot perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L161-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L161-L179

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_be.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandValuesShift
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
open GlobalTheory GlobalTheory.GelfValSym

theorem GlobalTheory.GelfValSym.tot_perm {n : ℕ} (s : Equiv.Perm (Fin n)) : ∀ (l : Fin n → ℂ) (k : ℕ),
    ∑ a, ∑ b, (Formalism.REAL.Amat (l ∘ s) ^ k) a b = ∑ a, ∑ b, (Formalism.REAL.Amat l ^ k) a b := by sorry
