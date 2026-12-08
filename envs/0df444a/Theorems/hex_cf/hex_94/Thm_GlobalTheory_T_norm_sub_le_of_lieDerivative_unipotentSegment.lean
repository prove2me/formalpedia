-- Prove2me | Theorems.hex_cf.hex_94.Thm_GlobalTheory_T_norm_sub_le_of_lieDerivative_unipotentSegment
-- name    : GlobalTheory.T.norm_sub_le_of_lieDerivative_unipotentSegment
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:44:48.032559+00:00
-- url     : https://prove2.me/theorems/cf94538f-f6bf-5dd4-b2d1-2e55a7c14272
-- title:
--   T: norm sub le of lie Derivative unipotent Segment
-- statement:
--   The T construction uses the norm sub le of lie Derivative unipotent Segment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSubLeOfLieDerivativeUnipotentSegmentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSubLeOfLieDerivativeUnipotentSegmentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_38.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSubLeOfLieDerivativeUnipotentSegment
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSubLeOfLieDerivativeUnipotentSegmentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_sub_le_of_lieDerivative_unipotentSegment : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ψ : Sm E a) (g : GA E a) (n : Matrix (Fin a) (Fin a) (Cinf E)) (u : ℝ → GL (Fin a) (Cinf E)) (M : ℝ), n * n = 0 → (∀ τ : ℝ, (u τ).val = 1 + τ • n) → (∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖lieD (toL n) ψ.1 (g * infGL E a (u τ))‖ ≤ M) → ‖ψ.1 (g * infGL E a (u 1)) - ψ.1 g‖ ≤ M := by sorry
