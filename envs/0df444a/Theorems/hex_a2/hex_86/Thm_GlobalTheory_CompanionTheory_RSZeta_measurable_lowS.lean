-- Prove2me | Theorems.hex_a2.hex_86.Thm_GlobalTheory_CompanionTheory_RSZeta_measurable_lowS
-- name    : GlobalTheory.CompanionTheory.RSZeta.measurable_lowS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:29.507128+00:00
-- url     : https://prove2.me/theorems/a28645de-43f7-5cb0-a538-4ba5ddb7d6d4
-- title:
--   RSZeta: measurable low S
-- statement:
--   The RSZeta construction uses the measurable low S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean#L56-L57

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta

theorem GlobalTheory.CompanionTheory.RSZeta.measurable_lowS {H : G2 → ℂ} (hH : Aut H) (σ : ℝ) (n : ℕ) : Measurable (lowS H σ n) := by sorry
