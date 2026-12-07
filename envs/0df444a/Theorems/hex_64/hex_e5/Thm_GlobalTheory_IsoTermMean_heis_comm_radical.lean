-- Prove2me | Theorems.hex_64.hex_e5.Thm_GlobalTheory_IsoTermMean_heis_comm_radical
-- name    : GlobalTheory.IsoTermMean.heis_comm_radical
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:19:37.42484+00:00
-- url     : https://prove2.me/theorems/64e5df03-749b-584a-82aa-06969d31e26f
-- title:
--   Iso Term Mean: heis comm radical
-- statement:
--   The Iso Term Mean construction uses the heis comm radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicTermMeanInvariantUnipotentRadical.lean#L281-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsotropicTermMeanInvariantUnipotentRadical.lean#L281-L289

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilCompatibleOfSameSplittingCharacterStatement
import Definitions.hex_15.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionUnipotentRadicalInvariantStatement
import Definitions.hex_89.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalTargetPreservesIsotropicMeanStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharactersStatement
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_f5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalMeanEqVolumeMulRationalMeanStatement
import Definitions.hex_0a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicTermMeanInvariantUnipotentRadical
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IsoTermMean
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
variable {D : D7}
local infixl:70 " ⬝ₘ " => HMul.hMul

theorem GlobalTheory.IsoTermMean.heis_comm_radical (V W : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (χS χT : (AE D)ˣ →* Circle)
    (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (hω : IsWeilDatumO ψ V W χS χT ω) {s : ℕ}
    (L : Matrix (Fin W.rank) (Fin s) D.host.E) (K : Matrix (Fin s) (Fin V.rank) (AE D)) (n' : NI W L)
    (f : WO V W → ℂ) (hf : IsThetaFunO ψ V W f) :
    heisO ψ V W ((L.map (incA D) : Matrix (Fin W.rank) (Fin s) (AE D)) ⬝ₘ K) (ω (1, (n' : GA D W)) f) =
      ω (1, (n' : GA D W)) (heisO ψ V W ((L.map (incA D) : Matrix (Fin W.rank) (Fin s) (AE D)) ⬝ₘ K) f) := by sorry
