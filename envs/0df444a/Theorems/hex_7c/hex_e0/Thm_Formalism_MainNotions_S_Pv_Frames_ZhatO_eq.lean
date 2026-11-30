-- Prove2me | Theorems.hex_7c.hex_e0.Thm_Formalism_MainNotions_S_Pv_Frames_ZhatO_eq
-- name    : Formalism.MainNotions.S.Pv.Frames.ZhatO_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:09.879572+00:00
-- url     : https://prove2.me/theorems/7ce0666e-f869-4ce6-9533-0d6bd9eac296
-- title:
--   Frames: Zhat O eq
-- statement:
--   The Frames construction uses the Zhat O eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L165-L169

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Pv.Frames.ZhatO_eq {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) (a b : Fin (r + 1)) :
    Zhat k r z z' g a b = (-1 : ℂ) ^ (r - b.val) * ZhatO k r z z' g a b := by sorry
