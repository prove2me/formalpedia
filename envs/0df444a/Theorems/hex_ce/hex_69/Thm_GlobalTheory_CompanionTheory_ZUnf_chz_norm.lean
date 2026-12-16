-- Prove2me | Theorems.hex_ce.hex_69.Thm_GlobalTheory_CompanionTheory_ZUnf_chz_norm
-- name    : GlobalTheory.CompanionTheory.ZUnf.chz_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:49.298473+00:00
-- url     : https://prove2.me/theorems/ce69c0c9-e4e8-5578-960a-1416211f0020
-- title:
--   ZUnf: chz norm
-- statement:
--   The ZUnf construction uses the chz norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiUnfolding.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiUnfolding.lean#L36-L37

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Definitions.hex_71.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFourierUnfolding
import Definitions.hex_74.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParam
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCellInvariantUnipotent
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_9e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowD
import Definitions.hex_1c.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainUnfoldingTwoSumsStatement
import Definitions.hex_97.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinTermsUniformlySummableStatement
import Definitions.hex_43.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCentreRationalFormStatement
import Definitions.hex_c8.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCentreCharacterCellStatement
import Definitions.hex_9c.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCosetsParamRationalStatement
import Definitions.hex_53.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiUnfolding
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fb.hex_ca.Thm_GlobalTheory_CompanionTheory_PcB_chz_norm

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
open PositivityTheory.Rg.Rsw
open GlobalTheory.CompanionTheory.ZUnf GlobalTheory.Eis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZUnf
open GlobalTheory.Eis
variable {D : D7} {n ρ p : ℕ}

theorem GlobalTheory.CompanionTheory.ZUnf.chz_norm {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) (b₀ : HermE D ρ) (a : hermA D ρ) :
    ‖chz ψ b₀ a‖ = 1 := by sorry
