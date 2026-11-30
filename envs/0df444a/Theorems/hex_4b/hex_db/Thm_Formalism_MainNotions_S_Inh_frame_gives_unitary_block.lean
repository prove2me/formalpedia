-- Prove2me | Theorems.hex_4b.hex_db.Thm_Formalism_MainNotions_S_Inh_frame_gives_unitary_block
-- name    : Formalism.MainNotions.S.Inh.frame_gives_unitary_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:44:52.227249+00:00
-- url     : https://prove2.me/theorems/4bdb2bf8-134e-48db-a9cd-37f671e7ef73
-- title:
--   Inh: frame gives unitary block
-- statement:
--   The Inh construction uses the frame gives unitary block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L752-L776
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L752-L776

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable (k r : ℕ)
variable {k r}

theorem Formalism.MainNotions.S.Inh.frame_gives_unitary_block (z : Fin (2 * r + k + 1) → ℂ) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hg : Formalism.MainNotions.S.IsFrameW k r z g) :
    ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ, Aᴴ * Hb k * A = Hb k ∧
      wbPart k r z = A *ᵥ (((Real.sqrt (Tz k r z) : ℝ) : ℂ) • bvec (Fin.last k)) := by sorry
