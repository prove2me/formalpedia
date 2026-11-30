-- Prove2me | Theorems.hex_4c.hex_94.Thm_Formalism_MainNotions_S_Pv_Frames_conjI_eq_self
-- name    : Formalism.MainNotions.S.Pv.Frames.conjI_eq_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:23:34.267535+00:00
-- url     : https://prove2.me/theorems/4c94e13d-6795-4c34-bedc-52989ce70e6a
-- title:
--   Frames: conj I eq self
-- statement:
--   The Frames construction uses the conj I eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L53-L59

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S

theorem Formalism.MainNotions.S.Pv.Frames.conjI_eq_self {k r : ℕ} {M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (h : ∀ i j, M i j ≠ 0 → dT k r i = dT k r j) : tTi k r * M * tT k r = M := by sorry
