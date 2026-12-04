-- Prove2me | Theorems.hex_a2.hex_d5.Thm_GlobalTheory_ArcNormOne_imForm_I_smul
-- name    : GlobalTheory.ArcNormOne.imForm_I_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:45.387777+00:00
-- url     : https://prove2.me/theorems/a2d50e67-389d-5f5a-971b-f0173ef6d888
-- title:
--   Arc Norm One: im Form I smul
-- statement:
--   The Arc Norm One construction uses the im Form I smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NormalisedTrivialisationNormOneComplexReading.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NormalisedTrivialisationNormOneComplexReading.lean#L111-L113

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_a9.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyOfFrameValues
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRingHomLift
import Definitions.hex_f6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalTrivialisationIffNormalisedArcStatement
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcAgreesAnalyticDictionaryStatement
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NormalisedTrivialisationNormOneComplexReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcNormOne

theorem GlobalTheory.ArcNormOne.imForm_I_smul {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (z₀ z : Fin g → ℂ) :
    imForm Hm z₀ (Complex.I • z) = -(hermForm Hm z₀ z).re := by sorry
