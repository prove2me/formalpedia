-- Prove2me | Theorems.hex_5f.hex_28.Thm_GlobalTheory_CovMass_realPtHom_injective
-- name    : GlobalTheory.CovMass.realPtHom_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:21:42.747143+00:00
-- url     : https://prove2.me/theorems/5f282fc1-fc77-51ec-96d3-b3c2aa77175d
-- title:
--   Cov Mass: real Pt Hom injective
-- statement:
--   The Cov Mass construction uses the real Pt Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphismCovolumeEqLatticeMass.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphismCovolumeEqLatticeMass.lean#L50-L55

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_84.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CovolIdx
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBPin
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralStabiliserNormalisedHaarStatement
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_ee.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhaseStatement
import Definitions.hex_0a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsTermAutomorphismsEqMovedStabilizerStatement
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeStabiliserCommensurableIntegralPointsStatement
import Definitions.hex_3c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphismCovolumeEqLatticeMass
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
open GlobalTheory GlobalTheory.CovMass
variable {D : D7} (X : HidaSetting D)

theorem GlobalTheory.CovMass.realPtHom_injective : Function.Injective (realPtHom X) := by sorry
