-- Prove2me | Theorems.hex_a0.hex_8e.Thm_Formalism_L2_S_Pv_HaarSubS_isHaarSub_SinfU
-- name    : Formalism.L2.S.Pv.HaarSubS.isHaarSub_SinfU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:29:06.87489+00:00
-- url     : https://prove2.me/theorems/a08e514b-a838-5f3c-9836-4d722dd82f07
-- title:
--   Haar Sub S: is Haar Sub Sinf U
-- statement:
--   The Haar Sub S construction uses the is Haar Sub Sinf U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L210-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSAsm.lean#L210-L220

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.S.Pv.HaarSubS.isHaarSub_SinfU (hD : SDecomp) (hN : MeasN) (hH : MeasH) {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
    (u : D.what₂.Word) : IsHaarSub (X.SinfU u) (Formalism.L2.SG.RealObj.muS X u) := by sorry
