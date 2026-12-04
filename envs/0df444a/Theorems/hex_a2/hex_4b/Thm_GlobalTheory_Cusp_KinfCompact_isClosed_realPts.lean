-- Prove2me | Theorems.hex_a2.hex_4b.Thm_GlobalTheory_Cusp_KinfCompact_isClosed_realPts
-- name    : GlobalTheory.Cusp.KinfCompact.isClosed_realPts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:27:45.415043+00:00
-- url     : https://prove2.me/theorems/a24be6f7-b042-518f-a5da-b9c54f41e255
-- title:
--   Kinf Compact: is Closed real Pts
-- statement:
--   The Kinf Compact construction uses the is Closed real Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCompactKinfAndConj.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCompactKinfAndConj.lean#L68-L77

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_b9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompMemGinfC
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArchimedeanMatrixUnitaryContinuousMultiplicative
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.KinfCompact
variable {D : D7}

theorem GlobalTheory.Cusp.KinfCompact.isClosed_realPts (V : HSp D) : IsClosed (GinfC V : Set (GA D V)) := by sorry
