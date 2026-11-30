-- Prove2me | Theorems.hex_60.hex_bb.Thm_GlobalTheory_CompanionTheory_GlLowest_eq_nil_of_wt_eq_zero
-- name    : GlobalTheory.CompanionTheory.GlLowest.eq_nil_of_wt_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:25.489245+00:00
-- url     : https://prove2.me/theorems/60bbd7a3-e7be-5c27-bdcf-e43f396c01fe
-- title:
--   Gl Lowest: eq nil of wt eq zero
-- statement:
--   The Gl Lowest construction uses the eq nil of wt eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L198-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LowDegreeAlgebraFacts.lean#L198-L204

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}

theorem GlobalTheory.CompanionTheory.GlLowest.eq_nil_of_wt_eq_zero {r : List (Fin n × Fin n)} (hr : IsRaising r) (h : wt r = 0) : r = [] := by sorry
