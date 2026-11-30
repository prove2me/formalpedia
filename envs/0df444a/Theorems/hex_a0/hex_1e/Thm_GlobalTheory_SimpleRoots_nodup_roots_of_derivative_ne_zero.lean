-- Prove2me | Theorems.hex_a0.hex_1e.Thm_GlobalTheory_SimpleRoots_nodup_roots_of_derivative_ne_zero
-- name    : GlobalTheory.SimpleRoots.nodup_roots_of_derivative_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T20:12:38.235454+00:00
-- url     : https://prove2.me/theorems/a01efe39-5420-4108-adf4-ea0b148692aa
-- title:
--   Simple Roots: nodup roots of derivative ne zero
-- statement:
--   The Simple Roots construction uses the nodup roots of derivative ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/NodupRootsOfDerivativeNeZero.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ToricGeometry/NodupRootsOfDerivativeNeZero.lean#L51-L59

import Mathlib
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_NodupRootsOfDerivativeNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Polynomial
open GlobalTheory GlobalTheory.SimpleRoots
variable {d : ℕ}

theorem GlobalTheory.SimpleRoots.nodup_roots_of_derivative_ne_zero {P : ℂ[X]} (hP : P ≠ 0)
    (h : ∀ y, P.eval y = 0 → P.derivative.eval y ≠ 0) : P.roots.Nodup := by sorry
