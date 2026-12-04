-- Prove2me | Theorems.hex_4c.hex_06.Thm_GlobalTheory_CompanionTheory_PoleBound_sphere_facts
-- name    : GlobalTheory.CompanionTheory.PoleBound.sphere_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:03:46.868876+00:00
-- url     : https://prove2.me/theorems/4c064e2b-a4ea-5fd8-890c-dcc3af11d121
-- title:
--   Pole Bound: sphere facts
-- statement:
--   The Pole Bound construction uses the sphere facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoleReality.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoleReality.lean#L117-L122

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_90.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoleReality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open PositivityTheory.Rg.Rsw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PoleBound

theorem GlobalTheory.CompanionTheory.PoleBound.sphere_facts {c z : ℂ} {ε : ℝ} (hε : 0 < ε) (hz : z ∈ sphere c ε) :
    z ∈ closedBall c ε ∧ z ≠ c := by sorry
