-- Prove2me | Theorems.hex_73.hex_ac.Thm_GlobalTheory_CompanionTheory_HolOm_lead_scale
-- name    : GlobalTheory.CompanionTheory.HolOm.lead_scale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:58:44.147156+00:00
-- url     : https://prove2.me/theorems/73acc12c-b5ae-555f-8420-2e26a7c2f7fb
-- title:
--   Hol Om: lead scale
-- statement:
--   The Hol Om construction uses the lead scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L110-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L110-L143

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

theorem GlobalTheory.CompanionTheory.HolOm.lead_scale (a : Fin n) (s : ℂ) (z : Matrix (Fin n) (Fin n) ℂ) {j : ℕ} (hj : j ≤ n) :
    lead j (z + s • (Matrix.single a a 1 * z)) = (if (a : ℕ) < j then 1 + s else 1) * lead j z := by sorry
