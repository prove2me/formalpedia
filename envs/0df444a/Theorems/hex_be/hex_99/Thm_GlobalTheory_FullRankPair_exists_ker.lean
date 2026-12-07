-- Prove2me | Theorems.hex_be.hex_99.Thm_GlobalTheory_FullRankPair_exists_ker
-- name    : GlobalTheory.FullRankPair.exists_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:26.1733+00:00
-- url     : https://prove2.me/theorems/be99cfd2-c18b-541a-ad39-5f40bb569535
-- title:
--   Full Rank Pair: exists ker
-- statement:
--   The Full Rank Pair construction uses the exists ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormValuation.lean#L43-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormValuation.lean#L43-L62

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FullRankPair
variable {k : Type} [Field k]

theorem GlobalTheory.FullRankPair.exists_ker {n d : ℕ} (Y₁ Y₂ : Matrix (Fin n) (Fin d) k) (h₁ : Y₁.rank = n)
    (h₂ : Y₂.rank = n) (hne : ∀ a : GL (Fin n) k, Y₁ ≠ a.1 * Y₂) :
    ∃ u : Fin d → k, Y₂ *ᵥ u = 0 ∧ Y₁ *ᵥ u ≠ 0 := by sorry
