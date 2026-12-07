-- Prove2me | Theorems.hex_72.hex_a5.Thm_GlobalTheory_RankCoinv_mem_lowRank_succ_sup_twistSpan_of_mem_lowRank
-- name    : GlobalTheory.RankCoinv.mem_lowRank_succ_sup_twistSpan_of_mem_lowRank
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:00.26651+00:00
-- url     : https://prove2.me/theorems/72a50431-0dfb-566c-ab12-5f0574e89319
-- title:
--   Rank Coinv: mem low Rank succ sup twist Span of mem low Rank
-- statement:
--   The Rank Coinv construction uses the mem low Rank succ sup twist Span of mem low Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowRankFiltrationStep.lean#L13-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowRankFiltrationStep.lean#L13-L73

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecompositionStatement
import Definitions.hex_2c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRankGeStatement
import Definitions.hex_80.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankBoxFunctionStableStatement
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_d2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankFiltrationStep
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.RankCoinv

theorem GlobalTheory.RankCoinv.mem_lowRank_succ_sup_twistSpan_of_mem_lowRank : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ), GlobalTheory.SplitFlip.IsUnif ϖ → ∀ (ν β : kˣ →* ℂˣ), (∀ x, ‖(ν x : ℂ)‖ = 1) → ν ϖ ≠ 1 → ∀ (r : ℕ), r < Fintype.card A → ∀ Φ ∈ (GlobalTheory.RankCoinv.lowRank r : Submodule ℂ (Matrix A D k → ℂ)), Φ ∈ GlobalTheory.RankCoinv.lowRank (r + 1) ⊔ GlobalTheory.RankCoinv.twistSpan ν β := by sorry
