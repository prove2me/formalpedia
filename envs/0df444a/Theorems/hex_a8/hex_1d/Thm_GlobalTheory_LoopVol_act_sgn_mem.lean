-- Prove2me | Theorems.hex_a8.hex_1d.Thm_GlobalTheory_LoopVol_act_sgn_mem
-- name    : GlobalTheory.LoopVol.act_sgn_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:11:46.860591+00:00
-- url     : https://prove2.me/theorems/a81d4f69-e46f-5844-83de-6685be0eb98f
-- title:
--   Loop Vol: act sgn mem
-- statement:
--   The Loop Vol construction uses the act sgn mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegerPointsCoverRealPointsRootCoordinates.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegerPointsCoverRealPointsRootCoordinates.lean#L86-L97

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
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealBesselSubgroupActsFrameUpperUnitriangularStatement
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalBesselFrameRealPlaceLinearIndependentStatement
import Definitions.hex_f5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalRootCoordinatesEqFrameMatrixStatement
import Definitions.hex_af.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameMatrixMemUnipotentStabilizerFrameGramStatement
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameGramMulEqConjTransposeMulFrameMatricesStatement
import Definitions.hex_b0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalFrameGramEmbedEqRealFrameGramStatement
import Definitions.hex_19.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointRationalIsometryActsFrameMatrixStatement
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalLinkConjugateMemIntegralRealPointsStatement
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegerPointsCoverRealPointsRootCoordinates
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
open scoped Classical
open MeasureTheory
open GlobalTheory GlobalTheory.LoopVol

theorem GlobalTheory.LoopVol.act_sgn_mem {r : ℕ} {Z P m : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hZ : IsUnit Z.det)
    (hP : Z * actSgn r = P) (hm : m ∈ GlobalTheory.LoopV.stabU Z) : actSgn r * m * actSgn r ∈ GlobalTheory.LoopV.stabU P := by sorry
