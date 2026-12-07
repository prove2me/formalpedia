-- Prove2me | Theorems.hex_5c.hex_db.Thm_GlobalTheory_ArchRep_sumPl_add_smul
-- name    : GlobalTheory.ArchRep.sumPl_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:37.857061+00:00
-- url     : https://prove2.me/theorems/5cdb40ad-8ed5-5a79-ae8b-d2d70f12e3af
-- title:
--   Arch Rep: sum Pl add smul
-- statement:
--   The Arch Rep construction uses the sum Pl add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftDarbouxAdelicSymplectic.lean#L186-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftDarbouxAdelicSymplectic.lean#L186-L193

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_9b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzOneParameterGroupFormula
import Definitions.hex_f8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPairingSpaceResultOfSchrodingerCoordinates
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_6e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLaws
import Definitions.hex_38.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExist
import Definitions.hex_a3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfComStatement
import Definitions.hex_96.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFrameCharacterFactorizationStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanPhaseSpaceCoordinatesFramesStatement
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOpArchimedeanVectorActsBySchrodingerTrStatement
import Definitions.hex_c2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousHomUnitaryRealPlacesOrthonormalJStatement
import Definitions.hex_79.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRhoApplyStatement
import Definitions.hex_ab.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionNormalisingSchrodingerOperStatement
import Definitions.hex_0e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSymplecticHomOfIndefiniteUnitaryStatement
import Definitions.hex_4b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieOfIndefiniteUnitaryLieRightAcStatement
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurEquivariantIsometryScalarStatement
import Definitions.hex_03.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqScalarCharacterOfDoubleCoverUnitaryStatement
import Definitions.hex_5b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticQuadraticOperatorEqSumSymplecticDualStatement
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadraticStatement
import Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadraticStatement
import Definitions.hex_a4.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftDarbouxAdelicSymplectic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchRep

theorem GlobalTheory.ArchRep.sumPl_add_smul {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (L : ∀ w, Module.End ℂ (V w)) (c : ι → ℂ) :
    GlobalTheory.RealLift.sumPl (fun w => L w + c w • 1) = GlobalTheory.RealLift.sumPl L + (∑ w, c w) • 1 := by sorry
