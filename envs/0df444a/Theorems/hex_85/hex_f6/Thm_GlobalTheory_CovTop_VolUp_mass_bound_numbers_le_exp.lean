-- Prove2me | Theorems.hex_85.hex_f6.Thm_GlobalTheory_CovTop_VolUp_mass_bound_numbers_le_exp
-- name    : GlobalTheory.CovTop.VolUp.mass_bound_numbers_le_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:56.750717+00:00
-- url     : https://prove2.me/theorems/85f6ca4c-1ac7-4d02-8582-6927955067d2
-- title:
--   Vol Up: mass bound numbers le exp
-- statement:
--   The Vol Up construction uses the mass bound numbers le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExplicitHeightBoundLogDiscriminant.lean#L6-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExplicitHeightBoundLogDiscriminant.lean#L6-L134

import Mathlib
import Definitions.hex_12.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExplicitHeightBoundLogDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp
set_option maxHeartbeats 2000000

theorem GlobalTheory.CovTop.VolUp.mass_bound_numbers_le_exp : ∀ (f r : ℕ) (L n g h rd P : ℝ), 2 ≤ f → 2 ≤ r → 1 ≤ L → (f : ℝ) * (r : ℝ) ^ 2 ≤ Real.exp L → 1 ≤ rd → Real.log rd ≤ 2 * L → 0 < n → Real.log n ≤ 2 * f * (r : ℝ) ^ 2 * Real.log g → Real.log g ≤ 30 * L → 0 < h → Real.log h ≤ f * Real.log rd + 2 * f * Real.log (1 + f * Real.log rd) → 0 ≤ P → P ≤ 2 ^ (r * (r - 1) / 2) * (2 * Real.pi) ^ (r - 1) * √r → n * (1000 * (f : ℝ) * (r : ℝ) ^ 3) ^ (f * r ^ 2) * (h * 3 ^ (2 * f) * ((3 : ℝ) ^ (2 * f * r ^ 2) * rd ^ ((f : ℝ) * ((r : ℝ) ^ 2 - 1) / 2) * P ^ f)) ≤ Real.exp (119 * (f * (r : ℝ) ^ 2 * L)) := by sorry
