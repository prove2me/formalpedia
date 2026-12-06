-- Prove2me | Theorems.hex_bf.hex_83.Thm_GlobalTheory_PsType_clear_upper_right
-- name    : GlobalTheory.PsType.clear_upper_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:23:27.761887+00:00
-- url     : https://prove2.me/theorems/bf83e076-e0dd-5116-b796-0b946759ea48
-- title:
--   Ps Type: clear upper right
-- statement:
--   The Ps Type construction uses the clear upper right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsStripClearingUpperRightPrincipalSeriesCong.lean#L74-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsStripClearingUpperRightPrincipalSeriesCong.lean#L74-L160

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_12.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetBlocks
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMemStatement
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupMulClosedStatement
import Definitions.hex_3e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsStripClearingUpperRightPrincipalSeriesCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
open GlobalTheory GlobalTheory.PsType
open ClearBlock

theorem GlobalTheory.PsType.clear_upper_right : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (ψ : Fin n → kˣ →* ℂˣ) (r : ℕ) (ϖ : k), Ordered ψ → Cut ψ r → ∀ j ∈ grp ψ, ∃ y ∈ strip ψ r ϖ 0,
      ∀ a b : Fin n, (a : ℕ) < r → r ≤ (b : ℕ) → (y⁻¹ * j).val a b = 0 := by sorry
