-- Prove2me | Theorems.hex_b1.hex_f8.Thm_GlobalTheory_T_siegel_cone_integral_finite
-- name    : GlobalTheory.T.siegel_cone_integral_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:34:47.920511+00:00
-- url     : https://prove2.me/theorems/b1f862f8-50a5-554e-a7b8-36241b3e8e51
-- title:
--   T: siegel cone integral finite
-- statement:
--   The T construction uses the siegel cone integral finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFiniteStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeIntegralFiniteStatement.lean#L8-L11

import Mathlib
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_75.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFiniteStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_cone_integral_finite : ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) {c : ℝ}, 0 < c → ∃ L : ℕ,
    ∫⁻ t in GlobalTheory.SiegelSet.cone r c, ENNReal.ofReal ((1 + ∏ i, t i) ^ L)⁻¹ *
      ENNReal.ofReal ((GlobalTheory.SiegelSet.modulus F n t * ∏ i, t i)⁻¹) < ⊤ := by sorry
