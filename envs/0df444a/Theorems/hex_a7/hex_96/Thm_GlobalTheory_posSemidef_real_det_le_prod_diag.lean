-- Prove2me | Theorems.hex_a7.hex_96.Thm_GlobalTheory_posSemidef_real_det_le_prod_diag
-- name    : GlobalTheory.posSemidef_real_det_le_prod_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:59:12.963018+00:00
-- url     : https://prove2.me/theorems/a7961b81-f8b3-5476-a4bc-4019bed905e9
-- title:
--   Global Theory: pos Semidef real det le prod diag
-- statement:
--   The Global Theory construction uses the pos Semidef real det le prod diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosSemidefRealDetLeProdDiag.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PosSemidefRealDetLeProdDiag.lean#L8-L10

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_81.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosSemidefRealDetLeProdDiag
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory

theorem GlobalTheory.posSemidef_real_det_le_prod_diag :
    ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) ℝ), G.PosSemidef → G.det ≤ ∏ i, G i i := by sorry
