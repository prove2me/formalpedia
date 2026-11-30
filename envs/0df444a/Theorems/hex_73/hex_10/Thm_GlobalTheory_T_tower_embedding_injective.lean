-- Prove2me | Theorems.hex_73.hex_10.Thm_GlobalTheory_T_tower_embedding_injective
-- name    : GlobalTheory.T.tower_embedding_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:35.937277+00:00
-- url     : https://prove2.me/theorems/73104a9f-630e-5c65-9eaa-98dbb4d74a0d
-- title:
--   T: tower embedding injective
-- statement:
--   The T construction uses the tower embedding injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerEmbeddingInjectiveStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerEmbeddingInjectiveStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjective
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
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

theorem GlobalTheory.T.tower_embedding_injective : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (n : ℕ), 1 ≤ n → ∀ ι : On p n →ₐ[O0 p] Ω, IsEmb T n ι → Function.Injective ι := by sorry
