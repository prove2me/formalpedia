-- Prove2me | Theorems.hex_98.hex_40.Thm_GlobalTheory_GelfValSym_amat_sub_swap
-- name    : GlobalTheory.GelfValSym.amat_sub_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:47:48.665123+00:00
-- url     : https://prove2.me/theorems/98404134-e0de-55d1-8af8-eb2bd41b5a6d
-- title:
--   Gelf Val Sym: amat sub swap
-- statement:
--   The Gelf Val Sym construction uses the amat sub swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandValuesShift.lean#L68-L72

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

theorem GlobalTheory.GelfValSym.amat_sub_swap {n : ℕ} (l : Fin n → ℂ) (p q : Fin n) (a b : Fin n) :
    Formalism.REAL.Amat l a b - Formalism.REAL.Amat (l ∘ Equiv.swap p q) a b =
      if a = b then l a - l (Equiv.swap p q a) else 0 := by sorry
