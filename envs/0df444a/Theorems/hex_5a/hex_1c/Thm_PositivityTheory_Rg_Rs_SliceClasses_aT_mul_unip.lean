-- Prove2me | Theorems.hex_5a.hex_1c.Thm_PositivityTheory_Rg_Rs_SliceClasses_aT_mul_unip
-- name    : PositivityTheory.Rg.Rs.SliceClasses.aT_mul_unip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:34:07.386895+00:00
-- url     : https://prove2.me/theorems/5a1c105b-26ba-5724-a72c-5265edf6c1ba
-- title:
--   Slice Classes: a T mul unip
-- statement:
--   The Slice Classes construction uses the a T mul unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceF.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceF.lean#L63-L70

import Definitions.hex_95.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceD
import Definitions.hex_3e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermFiniteOfSmaller
import Definitions.hex_4d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
import Definitions.hex_04.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermCofiniteIdealTransfer
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_cf.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLeftInvariantOfIsAutForm
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_34.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem PositivityTheory.Rg.Rs.SliceClasses.aT_mul_unip (N r : ℕ) (t : ℝ) (x : BlockIx N r → Ad E) :
    ∃ y : BlockIx N r → Ad E, aT E N r t * unip x = unip y * aT E N r t := by sorry
