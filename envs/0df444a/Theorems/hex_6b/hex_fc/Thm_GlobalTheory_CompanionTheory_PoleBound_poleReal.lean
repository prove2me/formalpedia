-- Prove2me | Theorems.hex_6b.hex_fc.Thm_GlobalTheory_CompanionTheory_PoleBound_poleReal
-- name    : GlobalTheory.CompanionTheory.PoleBound.poleReal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:06.858577+00:00
-- url     : https://prove2.me/theorems/6bfc14b9-7d19-540f-b84e-9d0863152261
-- title:
--   Pole Bound: pole Real
-- statement:
--   The Pole Bound construction uses the pole Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoleReality.lean#L139-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoleReality.lean#L139-L186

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

theorem GlobalTheory.CompanionTheory.PoleBound.poleReal : PoleReal := by sorry
