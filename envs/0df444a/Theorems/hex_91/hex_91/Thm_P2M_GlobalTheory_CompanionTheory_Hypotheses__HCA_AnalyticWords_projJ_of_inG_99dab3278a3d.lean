-- Prove2me | Theorems.hex_91.hex_91.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_projJ_of_inG_99dab3278a3d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_projJ_of_inG_99dab3278a3d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:53:09.852721+00:00
-- url     : https://prove2.me/theorems/91919f9d-aea1-503e-9120-bff3894c12e7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words proj J of in G 99dab3278a3d: P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words proj J of in G 99dab3278a3d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words proj J of in G 99dab3278a3d construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words proj J of in G 99dab3278a3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L40-L48

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeriesStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff NNReal ENNReal
open Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Jε" => ReciprocityTheory.ChartRestriction.DS.Jm

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_projJ_of_inG_99dab3278a3d {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : ReciprocityTheory.ChartRestriction.DS.inG ε X) :
    projJ ε X = X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«AnalyticWords».«projJ_of_inG» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_projJ_of_inG_99dab3278a3d
