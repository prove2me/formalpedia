-- Prove2me | Theorems.hex_d0.hex_06.Thm_GlobalTheory_Mean4Cauchy_exists_tendsto_of_log_pow_div_sqrt
-- name    : GlobalTheory.Mean4Cauchy.exists_tendsto_of_log_pow_div_sqrt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:19:05.041183+00:00
-- url     : https://prove2.me/theorems/d0067b54-3b68-4977-afc2-5abcd37798ea
-- title:
--   Mean4 Cauchy: exists tendsto of log pow div sqrt
-- statement:
--   The Mean4 Cauchy construction uses the exists tendsto of log pow div sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CauchyLogSqrtTendsto.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CauchyLogSqrtTendsto.lean#L6-L31

import Mathlib
import Definitions.hex_5c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.Mean4Cauchy

theorem GlobalTheory.Mean4Cauchy.exists_tendsto_of_log_pow_div_sqrt :
    ∀ (F : ℝ → ℝ) (C R₀ : ℝ) (d : ℕ),
      (∀ R R' : ℝ, R₀ ≤ R → R ≤ R' → |F R - F R'| ≤ C * Real.log R ^ d / Real.sqrt R) →
      ∃ L, Tendsto F atTop (𝓝 L) := by sorry
