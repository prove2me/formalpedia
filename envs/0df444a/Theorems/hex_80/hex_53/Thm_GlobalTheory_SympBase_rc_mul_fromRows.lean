-- Prove2me | Theorems.hex_80.hex_53.Thm_GlobalTheory_SympBase_rc_mul_fromRows
-- name    : GlobalTheory.SympBase.rc_mul_fromRows
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:38.384152+00:00
-- url     : https://prove2.me/theorems/80539354-5f0f-50cc-a2b4-6c9624fc6611
-- title:
--   Symp Base: rc mul from Rows
-- statement:
--   The Symp Base construction uses the rc mul from Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSymplecticTransform.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSymplecticTransform.lean#L22-L28

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}

theorem GlobalTheory.SympBase.rc_mul_fromRows (γ : Sp g) (τ : Matrix (Fin g) (Fin g) ℂ) :
    rc γ.mat * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) = fromRows (numer γ τ) (den γ τ) := by sorry
