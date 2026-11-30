-- Prove2me | Theorems.hex_6a.hex_7e.Thm_GlobalTheory_AlmostEt_TrTower_isSep_mul_right
-- name    : GlobalTheory.AlmostEt.TrTower.isSep_mul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:58:14.050155+00:00
-- url     : https://prove2.me/theorems/6a7e6211-29a2-510c-9332-7cd466d55acc
-- title:
--   Tr Tower: is Sep mul right
-- statement:
--   The Tr Tower construction uses the is Sep mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataTowerUnionAdjoin.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataTowerUnionAdjoin.lean#L20-L32

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedProperties
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumMulCosetRepresentativeTraceEqStatement
import Definitions.hex_16.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixerStatement
import Definitions.hex_99.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTowerUnionAdjoinOfGaloisFixedStatement
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.TrTower
variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L]

theorem GlobalTheory.AlmostEt.TrTower.isSep_mul_right {v : Valuation L ℝ≥0} {N : Subgroup G} {n : ℕ} {a b : Fin n → L} {c : L}
    (h : IsSep v N a b c) {d : L} (hd : d ∈ Fix L N) (hdv : v d ≤ 1) (hcd : v (c * d) ≤ 1) :
    IsSep v N (fun i => a i * d) b (c * d) := by sorry
