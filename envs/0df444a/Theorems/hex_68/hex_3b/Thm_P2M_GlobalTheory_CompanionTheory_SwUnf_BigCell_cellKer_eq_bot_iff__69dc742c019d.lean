-- Prove2me | Theorems.hex_68.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_SwUnf_BigCell_cellKer_eq_bot_iff__69dc742c019d
-- name    : P2M_GlobalTheory_CompanionTheory_SwUnf_BigCell_cellKer_eq_bot_iff__69dc742c019d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:02:47.387487+00:00
-- url     : https://prove2.me/theorems/683baf67-1658-5ec1-a1c7-4ee3b4ab2f1a
-- title:
--   P2 M Global Theory Companion Theory Sw Unf Big Cell cell Ker eq bot iff  69dc742c019d: P2 M Global Theory Companion Theory Sw Unf Big Cell cell Ker eq bot iff  69dc742c019d
-- statement:
--   The P2 M Global Theory Companion Theory Sw Unf Big Cell cell Ker eq bot iff  69dc742c019d construction uses the P2 M Global Theory Companion Theory Sw Unf Big Cell cell Ker eq bot iff  69dc742c019d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BigCellCosetsHermitianParam.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BigCellCosetsHermitianParam.lean#L68-L71

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_62.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCell
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableCell
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_74.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS GlobalTheory.Eis GlobalTheory.CompanionTheory.SwUnf
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect GlobalTheory.CompanionTheory.Hypotheses₂.WeilU
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwUnf GlobalTheory.CompanionTheory.SwUnf.BigCell
variable {K : Type} [Field K] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SwUnf_BigCell_cellKer_eq_bot_iff__69dc742c019d {E : Type} [Field E] (C : Matrix (Fin n) (Fin n) E) :
    LinearMap.ker C.mulVecLin = ⊥ ↔ IsUnit C.det := by sorry

alias «GlobalTheory».«CompanionTheory».«SwUnf».«BigCell».«cellKer_eq_bot_iff'» := P2M_GlobalTheory_CompanionTheory_SwUnf_BigCell_cellKer_eq_bot_iff__69dc742c019d
