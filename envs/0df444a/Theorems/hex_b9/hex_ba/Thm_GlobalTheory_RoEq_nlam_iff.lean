-- Prove2me | Theorems.hex_b9.hex_ba.Thm_GlobalTheory_RoEq_nlam_iff
-- name    : GlobalTheory.RoEq.nlam_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:17:52.548718+00:00
-- url     : https://prove2.me/theorems/b9badf26-907d-5809-acdc-605bfa7488cf
-- title:
--   Ro Eq: nlam iff
-- statement:
--   The Ro Eq construction uses the nlam iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointsTermAutomorphismsEqMovedStabilizer.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPointsTermAutomorphismsEqMovedStabilizer.lean#L129-L133

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_0f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatLinkPoints
import Definitions.hex_f5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentGroupsLatticesGlobalCoordinatesStatement
import Definitions.hex_ee.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MovedTermLatticeIsGlobalTermPhaseStatement
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_c4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointsTermAutomorphismsEqMovedStabilizer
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
noncomputable section
open GlobalTheory GlobalTheory.RoEq
variable {D : D7}

theorem GlobalTheory.RoEq.nlam_iff (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) :
    n ∈ NLam Λ F ↔ n ∈ NRat F ∧ Formalism.HermitianLatticesTheory.gmap n Λ = Λ := by sorry
