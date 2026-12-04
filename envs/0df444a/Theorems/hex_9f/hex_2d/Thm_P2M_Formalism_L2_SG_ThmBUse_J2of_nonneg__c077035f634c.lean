-- Prove2me | Theorems.hex_9f.hex_2d.Thm_P2M_Formalism_L2_SG_ThmBUse_J2of_nonneg__c077035f634c
-- name    : P2M_Formalism_L2_SG_ThmBUse_J2of_nonneg__c077035f634c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:27:30.776815+00:00
-- url     : https://prove2.me/theorems/9f2db6c0-c111-5318-a312-37213748e11a
-- title:
--   P2 M Formalism L2 SG Thm BUse J2of nonneg  c077035f634c: P2 M Formalism L2 SG Thm BUse J2of nonneg  c077035f634c
-- statement:
--   The P2 M Formalism L2 SG Thm BUse J2of nonneg  c077035f634c construction uses the P2 M Formalism L2 SG Thm BUse J2of nonneg  c077035f634c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/ThmBUse.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/ThmBUse.lean#L152-L155

import Mathlib
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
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
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmBUse
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData

theorem P2M_Formalism_L2_SG_ThmBUse_J2of_nonneg__c077035f634c {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word) (ν : X.B.I.Ginf → Measure X.B.I.Ginf)
    (γ : PN.Pts D.host.E D.R.rS) : 0 ≤ J2of Y u u' ν γ := by sorry

alias «Formalism».«L2».«SG».«ThmBUse».«J2of_nonneg'» := P2M_Formalism_L2_SG_ThmBUse_J2of_nonneg__c077035f634c
