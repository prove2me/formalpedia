-- Prove2me | Theorems.hex_9a.hex_08.Thm_Formalism_MainNotions_G_symbolGeneratorData_stmtEDF_proved
-- name    : Formalism.MainNotions.G.symbolGeneratorData.stmtEDF_proved
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:37.132137+00:00
-- url     : https://prove2.me/theorems/9a083191-5bc8-5a5a-a9cc-1153846bcfa7
-- title:
--   symbol Generator Data: stmt EDF proved
-- statement:
--   The symbol Generator Data construction uses the stmt EDF proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight.lean#L42-L46

import Definitions.hex_53.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_Lemma4OfRemainingStatements
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.G.symbolGeneratorData.stmtEDF_proved (Fm : Formalism.MainNotions.DFamP) : DerivativeStatementClosedDesign Fm := by sorry
