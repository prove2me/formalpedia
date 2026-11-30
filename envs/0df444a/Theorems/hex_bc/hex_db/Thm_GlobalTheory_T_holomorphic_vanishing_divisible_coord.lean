-- Prove2me | Theorems.hex_bc.hex_db.Thm_GlobalTheory_T_holomorphic_vanishing_divisible_coord
-- name    : GlobalTheory.T.holomorphic_vanishing_divisible_coord
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:48.030864+00:00
-- url     : https://prove2.me/theorems/bcdb908c-2ed1-4637-97d7-7c4b34525e00
-- title:
--   T: holomorphic vanishing divisible coord
-- statement:
--   The T construction uses the holomorphic vanishing divisible coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoordStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoordStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphic_vanishing_divisible_coord : ∀ {e : ℕ} (h : (Fin e → ℂ) → ℂ) (z0 : Fin e → ℂ) (r : ℝ) (k : Fin e), 0 < r → z0 k = 0 → AnalyticOnNhd ℂ h (Metric.ball z0 r) → (∀ z ∈ Metric.ball z0 r, z k = 0 → h z = 0) → ∃ g : (Fin e → ℂ) → ℂ, ContDiffOn ℝ ∞ g (Metric.ball z0 r) ∧ g z0 = fderiv ℂ h z0 (Pi.single k 1) ∧ ∀ z ∈ Metric.ball z0 r, h z = z k * g z := by sorry
