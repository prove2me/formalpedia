-- Prove2me | Theorems.hex_b7.hex_5e.Thm_GlobalTheory_T_twoLevelCuspForms_mul_mem_add_weight
-- name    : GlobalTheory.T.twoLevelCuspForms_mul_mem_add_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T15:38:12.479484+00:00
-- url     : https://prove2.me/theorems/b75ec134-7496-57c0-96e5-b85b3495c276
-- title:
--   T: two Level Cusp Forms mul mem add weight
-- statement:
--   The T construction uses the two Level Cusp Forms mul mem add weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelCuspFormsMulMemAddWeightStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLevelCuspFormsMulMemAddWeightStatement.lean#L9-L10

import Mathlib
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsMulMemAddWeight
import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_30.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelCuspFormsMulMemAddWeightStatement
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn GlobalTheory.CuspEmb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twoLevelCuspForms_mul_mem_add_weight : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (U C : Type) [Group U] [MulAction U C] (M : TwoLevels E r U C) (la mu : Wt M.Ψ r) (F G : C → Frame M.Ψ r → ℂ), F ∈ M.SS la → G ∈ M.SS mu → F * G ∈ M.SS (la + mu) := by sorry
