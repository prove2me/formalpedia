-- Prove2me | Theorems.hex_ba.hex_b9.Thm_Formalism_L2_S_Pv_Chart_stCoordV_surj
-- name    : Formalism.L2.S.Pv.Chart.stCoordV_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:09.337483+00:00
-- url     : https://prove2.me/theorems/bab94b32-917a-5005-9099-5c99e84c253f
-- title:
--   Chart: st Coord V surj
-- statement:
--   The Chart construction uses the st Coord V surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ChartC.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/ChartC.lean#L54-L63

import Definitions.hex_7d.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_StCoordVCoef
import Definitions.hex_14.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartLoc
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_47.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ChartC
import Definitions.hex_7c.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FormTransp
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_5d.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open MeasureTheory Finset NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.L2.SG.LocWSOf
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Chart
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Formalism.L2.SG.LocWSOf.Choice X θ) (u u' : D.what₂.Word)
  (w : Point D.host.E (D.R.rS + 1)) (γ : X.B.I.Ginf) (τ : D.what₂.Tau)
include C

theorem Formalism.L2.S.Pv.Chart.stCoordV_surj (hrep : IsPtRep X u u' w γ) (x : FreeE w → ℂ) :
    ∃ y ∈ Formalism.L2.SG.NGPin.StV X u u' γ (vOf X τ), Formalism.L2.SG.NGPin.stCoordV X u' w γ (vOf X τ) y = x := by sorry
