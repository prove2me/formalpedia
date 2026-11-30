-- Prove2me | Theorems.hex_b2.hex_99.Thm_GlobalTheory_T_complexFlagAtEmbeddingFrame_finrank_and_lowers
-- name    : GlobalTheory.T.complexFlagAtEmbeddingFrame_finrank_and_lowers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:22:59.31316+00:00
-- url     : https://prove2.me/theorems/b299d55e-81e0-5e19-ab69-a2cbe743dce9
-- title:
--   T: complex Flag At Embedding Frame finrank and lowers
-- statement:
--   The T construction uses the complex Flag At Embedding Frame finrank and lowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplexFlagAtEmbeddingFrameFinrankAndLowersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplexFlagAtEmbeddingFrameFinrankAndLowersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexFlagAtEmbeddingFrameFinrankAndLowers
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_2f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexFlagAtEmbeddingFrameFinrankAndLowersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.complexFlagAtEmbeddingFrame_finrank_and_lowers : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (φ : E →+* ℂ) (P : Matrix (Fin n) (Fin n) ℂ) (F : ℕ → Submodule (𝓞 E) (Fin n → E)), IsUnit P → (∀ b, Module.finrank ℂ (locFlag φ P F b) = Formalism.HN.rkK (F b)) ∧ ∀ c, ∀ T ∈ lowers F c, P⁻¹ * T.map φ * P ∈ lowers (locFlag φ P F) c := by sorry
