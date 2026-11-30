-- Prove2me | Theorems.hex_5f.hex_76.Thm_GlobalTheory_DenClear_exists_natMul_isIntegral
-- name    : GlobalTheory.DenClear.exists_natMul_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:30:40.971166+00:00
-- url     : https://prove2.me/theorems/5f766e2d-8d69-40ef-96e5-ca78cffc3e74
-- title:
--   Den Clear: exists nat Mul is Integral
-- statement:
--   The Den Clear construction uses the exists nat Mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralMultipleInLieLattice.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralMultipleInLieLattice.lean#L10-L18

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.DenClear
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.DenClear.exists_natMul_isIntegral (c : E) : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : E) * c) := by sorry
