-- Prove2me | Theorems.hex_c1.hex_0f.Thm_GlobalTheory_T_gaussian_temperate_growth
-- name    : GlobalTheory.T.gaussian_temperate_growth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:25.34467+00:00
-- url     : https://prove2.me/theorems/c10f0ea7-8ca7-5b04-b0a2-61372c2cc611
-- title:
--   T: gaussian temperate growth
-- statement:
--   The T construction uses the gaussian temperate growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianTemperateGrowthStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianTemperateGrowthStatement.lean#L7-L9

import Mathlib
import Definitions.hex_9a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianTemperateGrowth
import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_f2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianTemperateGrowthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ArchSch
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gaussian_temperate_growth : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Q : LinearMap.BilinForm ℝ V)
    (L : V →ₗ[ℝ] ℝ) (c : ℝ), Function.HasTemperateGrowth (fun x : V => ech (Q x x + L x + c)) := by sorry
