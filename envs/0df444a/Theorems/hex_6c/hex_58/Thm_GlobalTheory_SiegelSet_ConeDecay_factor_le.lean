-- Prove2me | Theorems.hex_6c.hex_58.Thm_GlobalTheory_SiegelSet_ConeDecay_factor_le
-- name    : GlobalTheory.SiegelSet.ConeDecay.factor_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:24:37.655576+00:00
-- url     : https://prove2.me/theorems/6c586cf8-c1ed-5c5d-b22e-9ee2a2bac9b4
-- title:
--   Cone Decay: factor le
-- statement:
--   The Cone Decay construction uses the factor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFinite.lean#L69-L76

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.ConeDecay

theorem GlobalTheory.SiegelSet.ConeDecay.factor_le {a M x : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hx : 0 ≤ x) (K : ℕ) :
    ((a * (1 + x)) ^ (K + 2))⁻¹ * (M * (1 + x) ^ K) ≤ M / a ^ (K + 2) * (1 + x ^ 2)⁻¹ := by sorry
