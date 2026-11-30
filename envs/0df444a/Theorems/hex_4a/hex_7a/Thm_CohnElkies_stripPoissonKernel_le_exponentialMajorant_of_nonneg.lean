-- Prove2me | Theorems.hex_4a.hex_7a.Thm_CohnElkies_stripPoissonKernel_le_exponentialMajorant_of_nonneg
-- name    : CohnElkies.stripPoissonKernel_le_exponentialMajorant_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:00.667982+00:00
-- url     : https://prove2.me/theorems/4a7ac191-d458-4531-b924-4a9457a0f65f
-- title:
--   CohnElkies.stripPoissonKernel_le_exponentialMajorant_of_nonneg
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Asymptotics Bornology Complex Filter Function MeasureTheory Metric Set
open scoped Filter FourierTransform Real SchwartzMap Topology

theorem CohnElkies.stripPoissonKernel_le_exponentialMajorant_of_nonneg
    {σ : ℝ} (hσ : 0 ≤ σ) (hσone : σ < 1)
    (T : ℝ) :
    stripPoissonKernel σ T ≤
      stripPoissonExponentialMajorant T := by sorry
