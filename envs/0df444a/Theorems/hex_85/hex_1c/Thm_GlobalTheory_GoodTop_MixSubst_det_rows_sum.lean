-- Prove2me | Theorems.hex_85.hex_1c.Thm_GlobalTheory_GoodTop_MixSubst_det_rows_sum
-- name    : GlobalTheory.GoodTop.MixSubst.det_rows_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:06:02.203092+00:00
-- url     : https://prove2.me/theorems/851ce6f4-fa91-5b05-8f61-24a9c95bcb85
-- title:
--   Mix Subst: det rows sum
-- statement:
--   The Mix Subst construction uses the det rows sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffLinearSubstitution.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffLinearSubstitution.lean#L16-L27

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_61.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffLinearSubstitution
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.GoodTop
open GlobalTheory.GoodTop.MixSubst
variable {n : ℕ}

theorem GlobalTheory.GoodTop.MixSubst.det_rows_sum (x : Fin n → Fin n → ℂ) (k : Fin n → Fin n → Fin n → ℂ) :
    (Matrix.of fun i d => ∑ c, x i c * k i c d).det =
      ∑ c : Fin n → Fin n, (∏ i, x i (c i)) * (Matrix.of fun i d => k i (c i) d).det := by sorry
