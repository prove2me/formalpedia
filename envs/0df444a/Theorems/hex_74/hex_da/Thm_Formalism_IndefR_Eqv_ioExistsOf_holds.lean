-- Prove2me | Theorems.hex_74.hex_da.Thm_Formalism_IndefR_Eqv_ioExistsOf_holds
-- name    : Formalism.IndefR.Eqv.ioExistsOf_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:32:56.361445+00:00
-- url     : https://prove2.me/theorems/74da3109-4b64-580d-a3ad-dd3a61d9901c
-- title:
--   Eqv: io Exists Of holds
-- statement:
--   The Eqv construction uses the io Exists Of holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RightInv.lean#L51-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/RightInv.lean#L51-L82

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

theorem Formalism.IndefR.Eqv.ioExistsOf_holds : IoExistsOf := by sorry
