-- Prove2me | Theorems.hex_8f.hex_12.Thm_GlobalTheory_CompanionTheory_ZUnf_CellGlue_exists_unit_lowerC
-- name    : GlobalTheory.CompanionTheory.ZUnf.CellGlue.exists_unit_lowerC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:09.816719+00:00
-- url     : https://prove2.me/theorems/8f12db32-15cb-5f84-a761-5647e98ebca9
-- title:
--   Cell Glue: exists unit lower C
-- statement:
--   The Cell Glue construction uses the exists unit lower C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeisenbergCosetsParamRational.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeisenbergCosetsParamRational.lean#L77-L89

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_66.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingHolds
import Definitions.hex_71.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFourierUnfolding
import Definitions.hex_74.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BigCellCosetsHermitianParam
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCellInvariantUnipotent
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_9e.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowD
import Definitions.hex_3c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelParabolicQuotientIffRowsStatement
import Definitions.hex_d5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCellBlockNormalFormStatement
import Definitions.hex_f7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBlockInvertibleCriterionStatement
import Definitions.hex_86.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicFactorizationRowsStatement
import Definitions.hex_1f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowsProportionalOfTransformStatement
import Definitions.hex_de.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowsOfWeylHeisenbergProductStatement
import Definitions.hex_2d.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylHeisenbergLeviRationalStatement
import Definitions.hex_43.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCentreRationalFormStatement
import Definitions.hex_75.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCosetsParamRational
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZUnf GlobalTheory.CompanionTheory.ZUnf.CellGlue
variable {K : Type} [Field K] {n ρ p : ℕ}

theorem GlobalTheory.CompanionTheory.ZUnf.CellGlue.exists_unit_lowerC {x r : Matrix (Fin (n + n)) (Fin (n + n)) K} (hx : IsUnit x.det) (hr : IsUnit r.det)
    (hS : IsSiegelP (x * r⁻¹)) : ∃ T : Matrix (Fin n) (Fin n) K, IsUnit T.det ∧ lowerC x = T * lowerC r := by sorry
