-- Prove2me | Theorems.hex_7b.hex_62.Thm_GlobalTheory_SepPer_realInputPar
-- name    : GlobalTheory.SepPer.realInputPar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:57:31.973281+00:00
-- url     : https://prove2.me/theorems/7b626669-f9f2-5029-9fce-90770d5b8c09
-- title:
--   Sep Per: real Input Par
-- statement:
--   The Sep Per construction uses the real Input Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BranchingHypothesesGridParametersLargeScale.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BranchingHypothesesGridParametersLargeScale.lean#L80-L107

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_3c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSignsMatchBranchingCoordinateEquivStatement
import Definitions.hex_62.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMinusSignsHalfOfEvenStatement
import Definitions.hex_46.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraParamOfEvenStatement
import Definitions.hex_ba.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InterlacedSignedParametersStatement
import Definitions.hex_ce.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsInterlacedSubSingleOfSpreadStatement
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSeparatedByOneStatement
import Definitions.hex_a2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGapStatement
import Definitions.hex_81.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedParametersBoundedStatement
import Definitions.hex_49.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridNumericalDataRealPlaceGapSizeBoundsStatement
import Definitions.hex_e8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingHypothesesGridParametersLargeScale
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SepPer

theorem GlobalTheory.SepPer.realInputPar : Ev fun {D} _ _ {sc} _ _ _ => ∀ (τ : D.what₂.Tau) (ε : Fin (D.R.r + 1) → Bool) (lam : Fin (D.R.r + 1) → ℝ)
    (ε' : Fin D.R.r → Bool) (mu : Fin D.R.r → ℝ), IsEnum (Node.par D sc.cGap (.core 0) τ) lam ε →
    IsEnum (dualPar (parB (Ptw D) 0 τ)) mu ε' → (∃ e, GlobalTheory.SepReal.Par e ε lam ε' mu (sc.b ^ 2)) ∧
      Real.log (8 * ((D.R.r : ℝ) + 1) * sc.b ^ 2) ≤ 6 * Real.log sc.b ∧ 0 ≤ Real.log sc.b := by sorry
