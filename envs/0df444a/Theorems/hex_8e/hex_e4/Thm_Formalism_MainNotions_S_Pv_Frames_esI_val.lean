-- Prove2me | Theorems.hex_8e.hex_e4.Thm_Formalism_MainNotions_S_Pv_Frames_esI_val
-- name    : Formalism.MainNotions.S.Pv.Frames.esI_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:08:54.088437+00:00
-- url     : https://prove2.me/theorems/8ee4d390-3a6d-5b5c-bba5-87a79c43da33
-- title:
--   Frames: es I val
-- statement:
--   The Frames construction uses the es I val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/BigCellConjI.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/BigCellConjI.lean#L18-L18

import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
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

theorem Formalism.MainNotions.S.Pv.Frames.esI_val {k r : ℕ} (a : Fin r) : (esI k r a).val = 2 * r + k - a.val := by sorry
