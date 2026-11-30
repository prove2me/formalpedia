-- Prove2me | Theorems.hex_49.hex_1a.Thm_GlobalTheory_UnipUnimod_small_ball
-- name    : GlobalTheory.UnipUnimod.small_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:15:37.091498+00:00
-- url     : https://prove2.me/theorems/491a1b81-5d47-5cd1-a870-9f6c50b26e88
-- title:
--   Unip Unimod: small ball
-- statement:
--   The Unip Unimod construction uses the small ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalInterConjugateClosedUnimodular.lean#L100-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentRadicalInterConjugateClosedUnimodular.lean#L100-L122

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass Metric
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.UnipUnimod
variable {k r : ℕ}

theorem GlobalTheory.UnipUnimod.small_ball {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 * R * (2 * δ) ≤ 1) (x : Mt k r) :
    μ (closedBall 0 R ∩ closedBall x δ) ≤ μ (closedBall (Matrix.of.symm (1 : Mat k r) : Mt k r) 1) := by sorry
