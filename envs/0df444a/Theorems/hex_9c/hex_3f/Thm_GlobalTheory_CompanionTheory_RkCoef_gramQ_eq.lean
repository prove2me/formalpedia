-- Prove2me | Theorems.hex_9c.hex_3f.Thm_GlobalTheory_CompanionTheory_RkCoef_gramQ_eq
-- name    : GlobalTheory.CompanionTheory.RkCoef.gramQ_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:32:59.77192+00:00
-- url     : https://prove2.me/theorems/9c3f0755-c111-50e3-803a-3eed1adc7b5e
-- title:
--   Rk Coef: gram Q eq
-- statement:
--   The Rk Coef construction uses the gram Q eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtendByZeroHermitianVal.lean#L283-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExtendByZeroHermitianVal.lean#L283-L283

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
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_11.hex_cc.Thm_GlobalTheory_SiegelWeilLitCompare_gramQ_eq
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

theorem GlobalTheory.CompanionTheory.RkCoef.gramQ_eq (W : HSp D) {p : ℕ} (x : Matrix (Fin W.rank) (Fin p) D.host.E) : gramQ W x = xᴴ * (W.gram * x) := by sorry
