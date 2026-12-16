-- Prove2me | Theorems.hex_b5.hex_8e.Thm_GlobalTheory_LogDescent_differentiableAt_logSecAt
-- name    : GlobalTheory.LogDescent.differentiableAt_logSecAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:37:02.256747+00:00
-- url     : https://prove2.me/theorems/b58ed4b3-0ae6-51e9-8ae4-835cb55f5d60
-- title:
--   Log Descent: differentiable At log Sec At
-- statement:
--   The Log Descent construction uses the differentiable At log Sec At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L138-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicDescentPunctPolydiscLogCover.lean#L138-L150

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bb.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicDescentPunctPolydiscLogCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDescent
open Complex Topology
variable {n a : ℕ} {ρ : ℝ} {h : (Fin n → ℂ) → ℂ}

theorem GlobalTheory.LogDescent.differentiableAt_logSecAt (z₀ : Fin n → ℂ) (hz₀ : ∀ k : Fin n, (k : ℕ) < a → z₀ k ≠ 0) :
    DifferentiableAt ℂ (logSecAt a z₀) z₀ := by sorry
