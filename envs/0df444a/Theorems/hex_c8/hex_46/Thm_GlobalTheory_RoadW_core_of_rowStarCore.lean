-- Prove2me | Theorems.hex_c8.hex_46.Thm_GlobalTheory_RoadW_core_of_rowStarCore
-- name    : GlobalTheory.RoadW.core_of_rowStarCore
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:38:42.504797+00:00
-- url     : https://prove2.me/theorems/c84681e8-cd22-5d74-9c96-59f41e883db1
-- title:
--   Road W: core of row Star Core
-- statement:
--   The Road W construction uses the core of row Star Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalCodimOneStalkDvr.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalCodimOneStalkDvr.lean#L35-L46

import Mathlib
import Definitions.hex_2c.hex_60.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_X0OfStarCondition
import Definitions.hex_99.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeakRepIso
import Definitions.hex_d7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepConjInvariant
import Definitions.hex_da.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClauseAtOfRepIso
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalCodimOneStalkDvr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut
open GlobalTheory GlobalTheory.RoadW

theorem GlobalTheory.RoadW.core_of_rowStarCore : GlobalTheory.RoadW.RowStarCore → GlobalTheory.RoadU.Core := by sorry
