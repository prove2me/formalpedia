-- Prove2me | Theorems.hex_6e.hex_a5.Thm_GlobalTheory_CharSplit_valuation_eq_zpow_unif
-- name    : GlobalTheory.CharSplit.valuation_eq_zpow_unif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:56:05.44861+00:00
-- url     : https://prove2.me/theorems/6ea5fa99-182a-5d26-b796-4b75356a82b0
-- title:
--   Char Split: valuation eq zpow unif
-- statement:
--   The Char Split construction uses the valuation eq zpow unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialCharacterUniformizerOrUnit.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialCharacterUniformizerOrUnit.lean#L9-L31

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnit
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.CharSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CharSplit.valuation_eq_zpow_unif {ϖ : kˣ} (hϖ : IsUnif ϖ) (d : kˣ) :
    ∃ e : ℤ, valuation k (d : k) = valuation k (ϖ : k) ^ e := by sorry
