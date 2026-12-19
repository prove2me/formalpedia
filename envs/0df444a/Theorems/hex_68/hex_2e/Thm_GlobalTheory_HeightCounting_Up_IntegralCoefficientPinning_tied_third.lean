-- Prove2me | Theorems.hex_68.hex_2e.Thm_GlobalTheory_HeightCounting_Up_IntegralCoefficientPinning_tied_third
-- name    : GlobalTheory.HeightCounting.Up.IntegralCoefficientPinning.tied_third
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T07:36:16.168981+00:00
-- url     : https://prove2.me/theorems/682ef598-6898-554c-af98-ec434f2c86e2
-- title:
--   Integral Coefficient Pinning: tied third
-- statement:
--   The Integral Coefficient Pinning construction uses the tied third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientDutyTiedAllStates.lean#L66-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientDutyTiedAllStates.lean#L66-L91

import Mathlib
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_3e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyConjunctionMono
import Definitions.hex_50.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PinOfNTrue
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_8b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FittingLaterStagesRowIsConstructionStateStatement
import Definitions.hex_2e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SizeParametersNonempty
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTied
import Definitions.hex_5c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTypesOfTypesTrueReal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_67.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FitsOL
import Definitions.hex_2a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GapRAllSt
import Definitions.hex_40.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_XiHTupTThird
import Definitions.hex_2e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypesWithLoc
import Definitions.hex_92.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEigenReadThirdLocalStatement
import Definitions.hex_06.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AgreeOfData
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_E0ReadThirdLocalOfCoeffStatement
import Definitions.hex_d9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyTiedAllStates
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_NRows_Inputs_hypO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.IntegralCoefficientPinning
open GlobalTheory.HeightCounting.Fin3 GlobalTheory.HeightCounting.Up.RealOfReading
set_option maxHeartbeats 4000000

theorem GlobalTheory.HeightCounting.Up.IntegralCoefficientPinning.tied_third : ∀ hL : GlobalTheory.Published.LocalLanglandsGL, PrN → GlobalTheory.NRows.HypothesesX → AllSt fun _ _ _ _ _ _ x => ∀ l : LC hL x, GlobalTheory.CoefDuty.EvO l.a.A l.mt.M l.c.ch l.c.tp.tup fun D' => SumRepresentations.hypO D' → Nonempty (GlobalTheory.NRows.Tied hL D') := by sorry
