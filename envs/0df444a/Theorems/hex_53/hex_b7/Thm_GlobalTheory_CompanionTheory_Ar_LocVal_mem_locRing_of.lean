-- Prove2me | Theorems.hex_53.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_mem_locRing_of
-- name    : GlobalTheory.CompanionTheory.Ar.LocVal.mem_locRing_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:56.295584+00:00
-- url     : https://prove2.me/theorems/53b73718-12d8-5ab0-b6c6-2771dbddf6b7
-- title:
--   Loc Val: mem loc Ring of
-- statement:
--   The Loc Val construction uses the mem loc Ring of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L183-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L183-L183

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocVal
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
variable {y w}

theorem GlobalTheory.CompanionTheory.Ar.LocVal.mem_locRing_of {a : Ω} {v : ℂ} (h : IsVal y w a v) : a ∈ locRing y w := by sorry
