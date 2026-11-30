-- Prove2me | Theorems.hex_89.hex_2f.Thm_Formalism_MainNotions_PlaneGram_stmtE
-- name    : Formalism.MainNotions.PlaneGram.stmtE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:26:48.735379+00:00
-- url     : https://prove2.me/theorems/892f9c0f-4c0f-5028-964a-ca7877be9bfb
-- title:
--   Plane Gram: stmt E
-- statement:
--   The Plane Gram construction uses the stmt E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments.lean#L22-L23

import Definitions.hex_db.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_PlaneGramTheoremOfLemmas
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
import Definitions.hex_76.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_UnitLevelOne
import Definitions.hex_75.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpan
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G

theorem Formalism.MainNotions.PlaneGram.stmtE (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.PlaneGramData.ClosedFormOfAdmitted D := by sorry
