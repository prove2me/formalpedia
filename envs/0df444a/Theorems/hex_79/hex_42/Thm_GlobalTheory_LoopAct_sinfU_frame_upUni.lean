-- Prove2me | Theorems.hex_79.hex_42.Thm_GlobalTheory_LoopAct_sinfU_frame_upUni
-- name    : GlobalTheory.LoopAct.sinfU_frame_upUni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:46:10.89645+00:00
-- url     : https://prove2.me/theorems/79420304-bfd7-5aaf-be0f-9535b177571d
-- title:
--   Loop Act: sinf U frame up Uni
-- statement:
--   The Loop Act construction uses the sinf U frame up Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealBesselSubgroupActsFrameUpperUnitriangular.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealBesselSubgroupActsFrameUpperUnitriangular.lean#L73-L82

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordCont
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingAffine
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBPin
import Definitions.hex_6a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabUMapEqOfRoots
import Definitions.hex_5e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealBesselSubgroupActsFrameUpperUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LoopAct
open scoped Classical

theorem GlobalTheory.LoopAct.sinfU_frame_upUni : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (y : X.B.I.Ginf), y ∈ X.SinfU u → ∀ v : NumberField.InfinitePlace X.B.I.F, ∃ M : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ, IsUpUni M ∧ GlobalTheory.LoopAct.IsMatOn (uMat (y v)) (Formalism.L2.SG.RealObj.frm X u 1 v) M := by sorry
