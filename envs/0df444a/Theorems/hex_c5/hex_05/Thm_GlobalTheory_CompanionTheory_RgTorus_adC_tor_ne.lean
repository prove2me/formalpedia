-- Prove2me | Theorems.hex_c5.hex_05.Thm_GlobalTheory_CompanionTheory_RgTorus_adC_tor_ne
-- name    : GlobalTheory.CompanionTheory.RgTorus.adC_tor_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:44.756488+00:00
-- url     : https://prove2.me/theorems/c505ef6f-6ff4-5238-a7ee-92f14f03b940
-- title:
--   Rg Torus: ad C tor ne
-- statement:
--   The Rg Torus construction uses the ad C tor ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusRestrictionRepresentation.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusRestrictionRepresentation.lean#L20-L27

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

theorem GlobalTheory.CompanionTheory.RgTorus.adC_tor_ne (θ : Fin n → ℝ) {p q : Fin n × Fin n} (h : p ≠ q) : adC (tor θ) p q = 0 := by sorry
