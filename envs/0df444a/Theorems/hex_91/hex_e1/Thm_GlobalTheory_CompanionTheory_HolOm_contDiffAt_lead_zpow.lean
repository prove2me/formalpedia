-- Prove2me | Theorems.hex_91.hex_e1.Thm_GlobalTheory_CompanionTheory_HolOm_contDiffAt_lead_zpow
-- name    : GlobalTheory.CompanionTheory.HolOm.contDiffAt_lead_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:43.820271+00:00
-- url     : https://prove2.me/theorems/91e1e039-2aa7-501e-9ae5-fb0a9d5bc1ae
-- title:
--   Hol Om: cont Diff At lead zpow
-- statement:
--   The Hol Om construction uses the cont Diff At lead zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L239-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L239-L245

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K

theorem GlobalTheory.CompanionTheory.HolOm.contDiffAt_lead_zpow (j : ℕ) (k : ℤ) {z : Matrix (Fin n) (Fin n) ℂ} (h : lead j z ≠ 0) :
    ContDiffAt ℂ ⊤ (fun z : Matrix (Fin n) (Fin n) ℂ => lead j z ^ k) z := by sorry
