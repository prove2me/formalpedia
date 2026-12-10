-- Prove2me | Theorems.hex_9b.hex_1d.Thm_GlobalTheory_Unf_DepFrames_gramQ_mul
-- name    : GlobalTheory.Unf.DepFrames.gramQ_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T09:16:37.788718+00:00
-- url     : https://prove2.me/theorems/9b1db903-6a66-5795-a69c-3d1edc99aa42
-- title:
--   Dep Frames: gram Q mul
-- statement:
--   The Dep Frames construction uses the gram Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DependentFramesFirstRelationMeanZero.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DependentFramesFirstRelationMeanZero.lean#L25-L27

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_e8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionLemmaOfWittCoreDescentStatement
import Definitions.hex_a4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompactStatement
import Definitions.hex_67.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralTsumNormalEigenfunctionsEqZeroStatement
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedThetaSeriesTermsLawsUnipotentRationalStatement
import Definitions.hex_fa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTermSeriesSummableModerateGrowthUniformStatement
import Definitions.hex_c6.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DependentFrameFirstColumnRelationStatement
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_8d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFlagUnipotentIsotropicBlockUnitriangularStatement
import Definitions.hex_83.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramMatrixOfColumnsUnitriangularConjEqStatement
import Definitions.hex_66.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransvectionTrivialAfterFlagUnipotentFixingStatement
import Definitions.hex_dc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DependentFramesFirstRelationMeanZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.DepFrames

theorem GlobalTheory.Unf.DepFrames.gramQ_mul {D : D7} (W : HSp D) {ρ : ℕ} (x : Matrix (Fin W.rank) (Fin ρ) D.host.E) (u : Matrix (Fin ρ) (Fin ρ) D.host.E) :
    gramQ W (x * u) = uᴴ * gramQ W x * u := by sorry
