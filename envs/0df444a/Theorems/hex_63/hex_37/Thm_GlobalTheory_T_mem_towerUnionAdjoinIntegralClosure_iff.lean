-- Prove2me | Theorems.hex_63.hex_37.Thm_GlobalTheory_T_mem_towerUnionAdjoinIntegralClosure_iff
-- name    : GlobalTheory.T.mem_towerUnionAdjoinIntegralClosure_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:15.163031+00:00
-- url     : https://prove2.me/theorems/63377bea-46c3-5690-b093-6470b29d1f70
-- title:
--   T: mem tower Union Adjoin Integral Closure iff
-- statement:
--   The T construction uses the mem tower Union Adjoin Integral Closure iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemTowerUnionAdjoinIntegralClosureIffStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemTowerUnionAdjoinIntegralClosureIffStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTowerUnionAdjoinIntegralClosureIff
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_c6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTowerUnionAdjoinIntegralClosureIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_towerUnionAdjoinIntegralClosure_iff : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (T : Tower p Ω) (s : (integralClosure (O0 p) Ω)), s ∈ towerAlg T ↔ (s : Ω) ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq) := by sorry
