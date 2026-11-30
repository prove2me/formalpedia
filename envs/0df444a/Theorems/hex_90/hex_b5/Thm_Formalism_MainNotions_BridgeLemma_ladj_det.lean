-- Prove2me | Theorems.hex_90.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_ladj_det
-- name    : Formalism.MainNotions.BridgeLemma.ladj_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:58.11913+00:00
-- url     : https://prove2.me/theorems/90b5568a-ce95-57c5-b37e-03381906f912
-- title:
--   Bridge Lemma: ladj det
-- statement:
--   The Bridge Lemma construction uses the ladj det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LadjFrame.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LadjFrame.lean#L22-L36

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem Formalism.MainNotions.BridgeLemma.ladj_det : (ladjG S).det ≠ 0 := by sorry
