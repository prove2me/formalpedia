-- Prove2me | Theorems.hex_66.hex_ce.Thm_GlobalTheory_T_gram_posDef_of_l2_definite
-- name    : GlobalTheory.T.gram_posDef_of_l2_definite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:39:00.828338+00:00
-- url     : https://prove2.me/theorems/66cec762-9b23-533a-99e8-f742f2c04b9c
-- title:
--   T: gram pos Def of l2 definite
-- statement:
--   The T construction uses the gram pos Def of l2 definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramPosDefOfL2DefiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramPosDefOfL2DefiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefOfL2Definite
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefOfL2DefiniteStatement
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_posDef_of_l2_definite : ∀ (S : Type) (Y : S → Type) [∀ σ, MeasurableSpace (Y σ)] (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ∀ σ, Measure (Y σ)) (v : ∀ σ, Y σ → ι → ℂ), IsFam μ v → (∀ c : ι → ℂ, l2 μ v c = 0 → c = 0) → (gram μ v).PosDef := by sorry
