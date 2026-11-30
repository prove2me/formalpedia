-- Prove2me | Theorems.hex_6c.hex_3e.Thm_Formalism_MainNotions_S_Pv_Frames_GPoint_turnPt
-- name    : Formalism.MainNotions.S.Pv.Frames.GPoint_turnPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:01:51.473566+00:00
-- url     : https://prove2.me/theorems/6c3e38e3-ef86-4afc-86b2-9a55fe1645bd
-- title:
--   Frames: GPoint turn Pt
-- statement:
--   The Frames construction uses the GPoint turn Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L104-L106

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

theorem Formalism.MainNotions.S.Pv.Frames.GPoint_turnPt {r : ℕ} (T T' : ℝ) (p : Point ℂ (r + 1)) : Gpt T T' (turnPt p) = Gpt T T' p := by sorry
