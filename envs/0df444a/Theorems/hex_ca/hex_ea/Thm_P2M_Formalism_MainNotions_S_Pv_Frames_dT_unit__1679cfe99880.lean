-- Prove2me | Theorems.hex_ca.hex_ea.Thm_P2M_Formalism_MainNotions_S_Pv_Frames_dT_unit__1679cfe99880
-- name    : P2M_Formalism_MainNotions_S_Pv_Frames_dT_unit__1679cfe99880
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:03:45.746733+00:00
-- url     : https://prove2.me/theorems/caeae031-0971-5438-b603-3a81eceb9b1b
-- title:
--   P2 M Formalism Main Notions S Pv Frames d T unit  1679cfe99880: P2 M Formalism Main Notions S Pv Frames d T unit  1679cfe99880
-- statement:
--   The P2 M Formalism Main Notions S Pv Frames d T unit  1679cfe99880 construction uses the P2 M Formalism Main Notions S Pv Frames d T unit  1679cfe99880 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesTor.lean#L26-L27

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

theorem P2M_Formalism_MainNotions_S_Pv_Frames_dT_unit__1679cfe99880 {k r : ℕ} (i : Fin (2 * r + k + 1)) : dT k r i * star (dT k r i) = 1 := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«Frames».«dT_unit'» := P2M_Formalism_MainNotions_S_Pv_Frames_dT_unit__1679cfe99880
