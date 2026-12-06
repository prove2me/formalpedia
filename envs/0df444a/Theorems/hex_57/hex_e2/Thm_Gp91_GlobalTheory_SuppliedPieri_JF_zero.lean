-- Prove2me | Theorems.hex_57.hex_e2.Thm_Gp91_GlobalTheory_SuppliedPieri_JF_zero
-- name    : Gp91.GlobalTheory.SuppliedPieri.JF_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:05:59.283806+00:00
-- url     : https://prove2.me/theorems/57e2cb09-971e-5dd4-b0ca-10def7c13448
-- title:
--   Supplied Pieri: JF zero
-- statement:
--   The Supplied Pieri construction uses the JF zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/N1AddEZLe.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/N1AddEZLe.lean#L35-L38

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_51.hex_9a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ImportsBisTer
import Definitions.hex_08.hex_26.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorWeightedBesselGapStatement
import Definitions.hex_2f.hex_51.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ExistsRegularRepBesselBigCellVectorEqBesselImpor
import Definitions.hex_91.hex_b2.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FamilyFunctionalSpanDualStatement
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermCmpWedgeEqDet
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_e4.hex_2d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_N1AddEZLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.SuppliedPieri

theorem Gp91.GlobalTheory.SuppliedPieri.JF_zero {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (g : B.Mat k r) :
    B.JF D 0 g = 0 := by sorry
