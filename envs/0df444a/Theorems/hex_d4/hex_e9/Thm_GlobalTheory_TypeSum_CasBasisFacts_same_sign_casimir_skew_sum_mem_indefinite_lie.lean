-- Prove2me | Theorems.hex_d4.hex_e9.Thm_GlobalTheory_TypeSum_CasBasisFacts_same_sign_casimir_skew_sum_mem_indefinite_lie
-- name    : GlobalTheory.TypeSum.CasBasisFacts.same_sign_casimir_skew_sum_mem_indefinite_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:32.05618+00:00
-- url     : https://prove2.me/theorems/d4e94855-73c7-50c8-91e3-aeb7905a8539
-- title:
--   Cas Basis Facts: same sign casimir skew sum mem indefinite lie
-- statement:
--   The Cas Basis Facts construction uses the same sign casimir skew sum mem indefinite lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L28-L33

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndefiniteUnitaryLieOrthonormalBasesProps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasisFacts
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasisFacts.same_sign_casimir_skew_sum_mem_indefinite_lie (ε : Fin n → Bool) (a b : Fin n) (hab : a ≠ b) (he : ε a = ε b) :
    inG ε (invSqrtTwo • (unitE a b - unitE b a)) := by sorry
