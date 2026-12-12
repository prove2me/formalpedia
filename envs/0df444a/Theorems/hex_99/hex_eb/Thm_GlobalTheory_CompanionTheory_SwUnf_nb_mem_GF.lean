-- Prove2me | Theorems.hex_99.hex_eb.Thm_GlobalTheory_CompanionTheory_SwUnf_nb_mem_GF
-- name    : GlobalTheory.CompanionTheory.SwUnf.nb_mem_GF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:20.038995+00:00
-- url     : https://prove2.me/theorems/99eb5251-0a8e-5477-aca7-51dbe48c7cdf
-- title:
--   Sw Unf: nb mem GF
-- statement:
--   The Sw Unf construction uses the nb mem GF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingHolds.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingHolds.lean#L108-L119

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_90.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__LeftInvOfIsSection_df7d465536a8a8e8
import Definitions.hex_8b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilSchrodingerRealParameter
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableCell
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_62.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCell
import Definitions.hex_c2.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFourierUnfoldingStatement
import Definitions.hex_1c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCellInvariantUnipotentStatement
import Definitions.hex_24.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParamStatement
import Definitions.hex_29.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorizationStatement
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwUnf
open GlobalTheory.Eis GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwUnf.nb_mem_GF {nb : hermA D n → G D n} (h : IsNMap nb) (l : ratHerm D n) : ∃ b : Matrix (Fin n) (Fin n) D.host.E,
    nb l.1 ∈ GF D n ∧ mat (nb l.1) = blk4 1 (b.map (incA D)) 0 1 := by sorry
