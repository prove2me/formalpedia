-- Prove2me | Theorems.hex_87.hex_c5.Thm_Formalism_IndefR_Eqv_rightInv_holds
-- name    : Formalism.IndefR.Eqv.rightInv_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:07:46.140861+00:00
-- url     : https://prove2.me/theorems/87c54421-107d-5b02-8a18-cf25151675f1
-- title:
--   Eqv: right Inv holds
-- statement:
--   The Eqv construction uses the right Inv holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RightInv.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RightInv.lean#L10-L31

import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_fd.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RightInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Eqv

theorem Formalism.IndefR.Eqv.rightInv_holds : RightInv := by sorry
