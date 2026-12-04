-- Prove2me | Theorems.hex_76.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_projL_le_bfc0806418a5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_projL_le_bfc0806418a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:54:29.116314+00:00
-- url     : https://prove2.me/theorems/76e5834c-d729-51fe-b1dc-0af8128b8cfe
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm proj L le bfc0806418a5: P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm proj L le bfc0806418a5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm proj L le bfc0806418a5 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Analytic Words mnorm proj L le bfc0806418a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L70-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticOnUJOfWordBound.lean#L70-L90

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_projL_le_bfc0806418a5 (ε : Fin n → Bool) (Y : Fin n → Fin n → ℂ) : mnorm (projL ε Y) ≤ (n : ℝ) ^ 2 * ‖Y‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«AnalyticWords».«mnorm_projL_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_mnorm_projL_le_bfc0806418a5
