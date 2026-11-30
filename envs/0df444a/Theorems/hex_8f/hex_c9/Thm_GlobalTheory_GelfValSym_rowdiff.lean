-- Prove2me | Theorems.hex_8f.hex_c9.Thm_GlobalTheory_GelfValSym_rowdiff
-- name    : GlobalTheory.GelfValSym.rowdiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:45.973131+00:00
-- url     : https://prove2.me/theorems/8fc94953-c4e0-51da-93f9-4c4b2be95b26
-- title:
--   Gelf Val Sym: rowdiff
-- statement:
--   The Gelf Val Sym construction uses the rowdiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L19-L43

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

theorem GlobalTheory.GelfValSym.rowdiff {n : ℕ} (l : Fin n → ℂ) (p q : Fin n) (hpq : q.val = p.val + 1) (b : Fin n) :
    Formalism.REAL.Amat l p b - Formalism.REAL.Amat l q b =
      if b = p then l p else if b = q then -1 - l q else 0 := by sorry
