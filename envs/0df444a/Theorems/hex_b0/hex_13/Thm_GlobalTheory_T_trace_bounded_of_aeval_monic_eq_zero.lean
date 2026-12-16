-- Prove2me | Theorems.hex_b0.hex_13.Thm_GlobalTheory_T_trace_bounded_of_aeval_monic_eq_zero
-- name    : GlobalTheory.T.trace_bounded_of_aeval_monic_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:59:20.440267+00:00
-- url     : https://prove2.me/theorems/b0133472-39b7-552e-a295-68683d6ea567
-- title:
--   T: trace bounded of aeval monic eq zero
-- statement:
--   The T construction uses the trace bounded of aeval monic eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraceBoundedOfAevalMonicEqZeroStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraceBoundedOfAevalMonicEqZeroStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceBoundedOfAevalMonicEqZero
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_bd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceBoundedOfAevalMonicEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trace_bounded_of_aeval_monic_eq_zero : ∀ (p : Polynomial ℤ), p.Monic → ∀ n : ℕ, ∃ K : ℝ, ∀ M : Matrix (Fin n) (Fin n) ℤ, Polynomial.aeval M p = 0 → ((M.trace : ℤ) : ℝ) ≤ K := by sorry
