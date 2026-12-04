-- Prove2me | Theorems.hex_9c.hex_e7.Thm_Formalism_IndefR_Eqv_UI_brg_isBridge
-- name    : Formalism.IndefR.Eqv.UI.brg_isBridge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:48:04.771646+00:00
-- url     : https://prove2.me/theorems/9ce7f85f-8d2d-5f7a-a9fe-a17618741399
-- title:
--   UI: brg is Bridge
-- statement:
--   The UI construction uses the brg is Bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/UnimodInst.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/UnimodInst.lean#L161-L162

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open scoped Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.UI
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (V : HSp D)
variable {D V}

theorem Formalism.IndefR.Eqv.UI.brg_isBridge (fr : Frames D V) : Formalism.L2.SG.AdBridge.IsBridge (instV fr) (brg fr) := by sorry
