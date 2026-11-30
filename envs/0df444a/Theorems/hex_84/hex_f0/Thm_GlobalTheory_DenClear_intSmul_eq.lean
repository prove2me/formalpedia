-- Prove2me | Theorems.hex_84.hex_f0.Thm_GlobalTheory_DenClear_intSmul_eq
-- name    : GlobalTheory.DenClear.intSmul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:46:10.52052+00:00
-- url     : https://prove2.me/theorems/84f0886b-8e06-55c1-bb81-799e8121159b
-- title:
--   Den Clear: int Smul eq
-- statement:
--   The Den Clear construction uses the int Smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralMultipleInLieLattice.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralMultipleInLieLattice.lean#L20-L21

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

theorem GlobalTheory.DenClear.intSmul_eq {r : ℕ} (a : 𝓞 E) (w : Fin r → E) : a • w = (a : E) • w := by sorry
