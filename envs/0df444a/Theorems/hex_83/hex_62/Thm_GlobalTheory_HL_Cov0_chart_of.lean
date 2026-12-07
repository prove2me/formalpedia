-- Prove2me | Theorems.hex_83.hex_62.Thm_GlobalTheory_HL_Cov0_chart_of
-- name    : GlobalTheory.HL.Cov0.chart_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:01.357501+00:00
-- url     : https://prove2.me/theorems/83625d25-5da1-59f3-ab8b-23df89ce7376
-- title:
--   Cov0: chart of
-- statement:
--   The Cov0 construction uses the chart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralStabiliserNormalisedHaar.lean#L25-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralStabiliserNormalisedHaar.lean#L25-L92

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_5c.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_ChartCG
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinates
import Definitions.hex_6b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StMatSpec
import Definitions.hex_29.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatEqOfIndep
import Definitions.hex_ca.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StMatIntIff
import Definitions.hex_06.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralStabiliserNormalisedHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.Cov0
open Formalism.L2.SG.RealObj Formalism.L2.S.Pv.Chart Formalism.MainNotions.S.ThB Formalism.L2.SG.LocWSOf

theorem GlobalTheory.HL.Cov0.chart_of {D : D7} (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (t : TauC Y u u')
    (w : Point D.host.E (D.R.rS + 1)) (γw s s' : X.B.I.Ginf) (hrep : IsPtRep X u u' w γw) (hs : s ∈ X.SinfU u)
    (hs' : s' ∈ X.SinfU u') (hpt : t.pt.1 = s * γw * s'⁻¹) :
    ∃ BX : FreeE w → (FreeE w → ℂ) → (FreeE w → ℂ) → ℂ,
        (∀ p, Measurable (fun z : (FreeE w → ℂ) × (FreeE w → ℂ) => BX p z.1 z.2)) ∧
        (∀ p (x x' y y' : FreeE w → ℂ), (∀ q, Formalism.L2.SG.NGCut.StabilizerCovolume.ht q < Formalism.L2.SG.NGCut.StabilizerCovolume.ht p →
          x q = x' q ∧ y q = y' q) → BX p x y = BX p x' y') ∧
        (∀ p (x : FreeE w → ℂ), BX p x 0 = 0) ∧
        Measurable (stCoord X u' w γw) ∧
        MeasurableSet (StInf X u u' γw) ∧
        Set.InjOn (stCoord X u' w γw) (StInf X u u' γw) ∧
        (∀ x, ∃ z ∈ StInf X u u' γw, stCoord X u' w γw z = x) ∧
        (∀ z₁ ∈ StInf X u u' γw, ∀ z₂ ∈ StInf X u u' γw,
          z₁ * z₂ ∈ StInf X u u' γw ∧
          stCoord X u' w γw (z₁ * z₂) =
            Formalism.L2.SG.NGCut.SplitEmbedding.lawX BX (stCoord X u' w γw z₁) (stCoord X u' w γw z₂)) ∧
        (∀ r ∈ Formalism.L2.SG.TermOp.Vanish.Rset t, s⁻¹ * r * s ∈ StInf X u u' γw) := by sorry
