-- Prove2me | Theorems.hex_84.hex_25.Thm_Formalism_MainNotions_BridgeRowsGenus_cycSplitAt_of
-- name    : Formalism.MainNotions.BridgeRowsGenus.cycSplitAt_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:40.954606+00:00
-- url     : https://prove2.me/theorems/8425bcf0-b2d7-51fc-bd43-fa9153e4f653
-- title:
--   Bridge Rows Genus: cyc Split At of
-- statement:
--   The Bridge Rows Genus construction uses the cyc Split At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfLocalDiscriminant.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfLocalDiscriminant.lean#L83-L85

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory

theorem Formalism.MainNotions.BridgeRowsGenus.cycSplitAt_of (h : CycLocType) : CycSplitAt := by sorry
