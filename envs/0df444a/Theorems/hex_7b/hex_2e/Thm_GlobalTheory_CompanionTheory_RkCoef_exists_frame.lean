-- Prove2me | Theorems.hex_7b.hex_2e.Thm_GlobalTheory_CompanionTheory_RkCoef_exists_frame
-- name    : GlobalTheory.CompanionTheory.RkCoef.exists_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:18:57.042671+00:00
-- url     : https://prove2.me/theorems/7b2ec5ad-6c36-5ffd-b393-4c84f030dc1a
-- title:
--   Rk Coef: exists frame
-- statement:
--   The Rk Coef construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtendByZeroHermitianVal.lean#L403-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtendByZeroHermitianVal.lean#L403-L417

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_ed.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierCoefficientConjugation
import Definitions.hex_e7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalForm
import Definitions.hex_c9.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankDirectSumHermitianLt
import Definitions.hex_9f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviFactor
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionLeftInvariantRationalParabolic
import Definitions.hex_07.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvariance
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResEtaOfIsWeilSch
import Definitions.hex_97.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendByZeroHermitianVal
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_68.hex_4a.Thm_Formalism_FourierDecayAlt_P_S3x5_exists_frame
import Theorems.hex_0b.hex_72.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_frame
import Theorems.hex_bc.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_exists_frame
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_AdLat_Complete_exists_frame
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_05.hex_a0.Thm_GlobalTheory_InertIwasawaIso_exists_frame
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_IsoTorus_exists_frame
import Theorems.hex_e7.hex_b9.Thm_GlobalTheory_LatticeMinuscule_exists_frame
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_5b.hex_b3.Thm_GlobalTheory_Mem_DivInhab_exists_frame
import Theorems.hex_9c.hex_e1.Thm_GlobalTheory_Mem_RowsModel_exists_frame
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_02.hex_14.Thm_GlobalTheory_SplitFrame_exists_frame
import Theorems.hex_b2.hex_6d.Thm_GlobalTheory_StdFrames_exists_frame
import Theorems.hex_61.hex_a5.Thm_GlobalTheory_StdUnn_Frame_exists_frame
import Theorems.hex_4b.hex_01.Thm_GlobalTheory_UnramSelfDual_exists_frame
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_32.hex_48.Thm_GlobalTheory_VolPairExists_exists_frame
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L GlobalTheory.CompanionTheory.PcFc GlobalTheory.CompanionTheory.FourierN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RkCoef
variable {D : D7} {a b c n r t : ℕ}

theorem GlobalTheory.CompanionTheory.RkCoef.exists_frame (W : HSp D) (hn : W.rank + t = n) (x₀ : Matrix (Fin W.rank) (Fin W.rank) D.host.E) (h0 : x₀.det ≠ 0)
    (x : Matrix (Fin W.rank) (Fin n) D.host.E) (hx : W.rank ≤ (gramQ W x).rank) :
    ∃ a : GL (Fin n) D.host.E, L.ext0 hn x₀ * a.1 = x := by sorry
