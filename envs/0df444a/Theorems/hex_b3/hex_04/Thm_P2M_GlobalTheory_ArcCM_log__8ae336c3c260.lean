-- Prove2me | Theorems.hex_b3.hex_04.Thm_P2M_GlobalTheory_ArcCM_log__8ae336c3c260
-- name    : P2M_GlobalTheory_ArcCM_log__8ae336c3c260
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:48:33.785586+00:00
-- url     : https://prove2.me/theorems/b304e024-6aaf-5437-9e07-4bc574eec0c0
-- title:
--   P2 M Global Theory Arc CM log  8ae336c3c260: P2 M Global Theory Arc CM log  8ae336c3c260
-- statement:
--   The P2 M Global Theory Arc CM log  8ae336c3c260 construction uses the P2 M Global Theory Arc CM log  8ae336c3c260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QuotientBoundOfKillDetectConstantRoom.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/QuotientBoundOfKillDetectConstantRoom.lean#L40-L49

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_59.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FinitePlaceArcs_BeSumPf
import Definitions.hex_f5.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecConj
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QbridgeOfNumGood
import Definitions.hex_80.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmFamilyFunctionalsDetectLowCoefficients
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcDatumFamilyFunctionalBoundedLinearOnCuspForStatement
import Definitions.hex_77.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QuotientBoundOfKillDetectConstantRoom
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

theorem P2M_GlobalTheory_ArcCM_log__8ae336c3c260 {D : D7} (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ)
    (hlat : Submodule.IsLattice B.KO (B.Mlat j ka)) :
    Real.log (WeightFamilies.rhoP B CR Tt cc j ka : ℝ) ≤ Real.log (Module.finrank B.KO (B.Cusp j ka) : ℝ) := by sorry

alias «GlobalTheory».«ArcCM».«log₂» := P2M_GlobalTheory_ArcCM_log__8ae336c3c260
