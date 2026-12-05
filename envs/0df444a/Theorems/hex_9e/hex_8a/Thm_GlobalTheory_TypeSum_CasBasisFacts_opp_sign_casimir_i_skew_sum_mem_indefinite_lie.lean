-- Prove2me | Theorems.hex_9e.hex_8a.Thm_GlobalTheory_TypeSum_CasBasisFacts_opp_sign_casimir_i_skew_sum_mem_indefinite_lie
-- name    : GlobalTheory.TypeSum.CasBasisFacts.opp_sign_casimir_i_skew_sum_mem_indefinite_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:49.408024+00:00
-- url     : https://prove2.me/theorems/9e8a097a-7b56-5097-b3c5-777b1cf0e9b2
-- title:
--   Cas Basis Facts: opp sign casimir i skew sum mem indefinite lie
-- statement:
--   The Cas Basis Facts construction uses the opp sign casimir i skew sum mem indefinite lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IndefiniteUnitaryLieOrthonormalBasesProps.lean#L49-L54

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

theorem GlobalTheory.TypeSum.CasBasisFacts.opp_sign_casimir_i_skew_sum_mem_indefinite_lie (ε : Fin n → Bool) (a b : Fin n) (hab : a ≠ b) (he : ε a ≠ ε b) :
    inG ε ((invSqrtTwo * Complex.I) • (unitE a b - unitE b a)) := by sorry
