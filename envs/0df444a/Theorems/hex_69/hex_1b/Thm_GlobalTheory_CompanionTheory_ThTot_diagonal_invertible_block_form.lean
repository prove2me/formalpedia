-- Prove2me | Theorems.hex_69.hex_1b.Thm_GlobalTheory_CompanionTheory_ThTot_diagonal_invertible_block_form
-- name    : GlobalTheory.CompanionTheory.ThTot.diagonal_invertible_block_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:04:03.439337+00:00
-- url     : https://prove2.me/theorems/691b76cf-3756-55f8-ab79-d590de5385b0
-- title:
--   Th Tot: diagonal invertible block form
-- statement:
--   The Th Tot construction uses the diagonal invertible block form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTotalOfHeckeEta.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTotalOfHeckeEta.lean#L50-L57

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_e6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsIsCovolOneRatMx
import Definitions.hex_14.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroCoefficientTotalStatement
import Definitions.hex_2f.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaTotalStatement
import Definitions.hex_e9.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StepTotalOfProductsStatement
import Definitions.hex_26.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductThetaOfSchwartzTensorStatement
import Definitions.hex_ac.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductMeasureStatementStatement
import Definitions.hex_3d.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzTensorDensityStatement
import Definitions.hex_00.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationContinuityStatement
import Definitions.hex_81.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationKFiniteStatement
import Definitions.hex_17.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMajorantStatement
import Definitions.hex_d6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCompactnessStatement
import Definitions.hex_13.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneMajorantStatement
import Definitions.hex_94.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotalStatement
import Definitions.hex_0e.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTotalOfEuclideanStatement
import Definitions.hex_2d.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTotalOfHeckeEta
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot
variable {D : D7}

theorem GlobalTheory.CompanionTheory.ThTot.diagonal_invertible_block_form {ρ : ℕ} {b : HermE D (ρ + 1)} (hb : IsDiagInv b) :
    IsBlockSL2Embedding b (subH b (Fin.castAdd 1)) (subH b (Fin.natAdd ρ)) := by sorry
