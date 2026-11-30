-- Prove2me | Theorems.hex_8e.hex_a0.Thm_GlobalTheory_CompanionTheory_RgTorus_adC_tor_self
-- name    : GlobalTheory.CompanionTheory.RgTorus.adC_tor_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:45.615155+00:00
-- url     : https://prove2.me/theorems/8ea0f0d7-b60c-5266-aa36-4b04bd61fb6c
-- title:
--   Rg Torus: ad C tor self
-- statement:
--   The Rg Torus construction uses the ad C tor self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusRestrictionRepresentation.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusRestrictionRepresentation.lean#L29-L37

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRestrictionRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTorus
open PositivityTheory.RgDs.K
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgTorus.adC_tor_self (θ : Fin n → ℝ) (p : Fin n × Fin n) :
    adC (tor θ) p p = Complex.exp (((θ p.1 - θ p.2 : ℝ) : ℂ) * Complex.I) := by sorry
