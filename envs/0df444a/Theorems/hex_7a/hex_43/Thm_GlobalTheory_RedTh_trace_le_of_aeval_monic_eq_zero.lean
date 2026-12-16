-- Prove2me | Theorems.hex_7a.hex_43.Thm_GlobalTheory_RedTh_trace_le_of_aeval_monic_eq_zero
-- name    : GlobalTheory.RedTh.trace_le_of_aeval_monic_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:05:53.432893+00:00
-- url     : https://prove2.me/theorems/7a438601-1ac8-5bcb-b100-2bb51ef5d87f
-- title:
--   Red Th: trace le of aeval monic eq zero
-- statement:
--   The Red Th construction uses the trace le of aeval monic eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraceBoundedOfAevalMonicEqZero.lean#L7-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraceBoundedOfAevalMonicEqZero.lean#L7-L50

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceBoundedOfAevalMonicEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.RedTh

theorem GlobalTheory.RedTh.trace_le_of_aeval_monic_eq_zero :
    ∀ (p : Polynomial ℤ), p.Monic → ∀ n : ℕ, ∃ K : ℝ, ∀ M : Matrix (Fin n) (Fin n) ℤ,
      Polynomial.aeval M p = 0 → ((M.trace : ℤ) : ℝ) ≤ K := by sorry
