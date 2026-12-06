-- Prove2me | Theorems.hex_7f.hex_fa.Thm_GlobalTheory_ArcCM_absA_wtA_eq
-- name    : GlobalTheory.ArcCM.absA_wtA_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:45:42.100171+00:00
-- url     : https://prove2.me/theorems/7ffa5fab-0acb-57e3-9d85-248185673962
-- title:
--   Arc CM: abs A wt A eq
-- statement:
--   The Arc CM construction uses the abs A wt A eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmFamilyFunctionalsDetectLowCoefficients.lean#L54-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmFamilyFunctionalsDetectLowCoefficients.lean#L54-L73

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_16.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbsNormHalfDifferentDvdDiscr
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemFormsLowCoeffsVanishIffFourierJacobiStatement
import Definitions.hex_15.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFamilyMemberFunctionalNeZeroStatement
import Definitions.hex_73.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ModelsAtOfGoodLevel
import Definitions.hex_80.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
open GlobalTheory GlobalTheory.ArcCM

theorem GlobalTheory.ArcCM.absA_wtA_eq {D : D7} (T : Core D) (j : ℕ) (hD : IsDatW D j (T.Q.Dw j)) (hH : T.Q.PinHost)
    (w : WeightFamilies.Wt D j) :
    GlobalTheory.ArcCM.absA (T.Q.Dw j) (wtA w) = ∑ τ, ((∑ i, w.aP τ i) + ∑ i, w.aM τ i) := by sorry
