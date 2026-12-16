-- Prove2me | Theorems.hex_c8.hex_0c.Thm_GlobalTheory_T_exists_detPowerSection_ne_zero_definite
-- name    : GlobalTheory.T.exists_detPowerSection_ne_zero_definite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:10:58.932555+00:00
-- url     : https://prove2.me/theorems/c80c8c4a-dc09-55af-a0ad-8c1bc55c1558
-- title:
--   T: exists det Power Section ne zero definite
-- statement:
--   The T construction uses the exists det Power Section ne zero definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDetPowerSectionNeZeroDefiniteStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDetPowerSectionNeZeroDefiniteStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetPowerSectionNeZeroDefinite
import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetPowerSectionNeZeroDefiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_detPowerSection_ne_zero_definite : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r), (∀ γ ∈ X.Γ, γ = 1) → (X.p0 = 0 ∨ X.p0 = r) → ∀ s : ℕ, ∀ x ∈ X.dom, ∃ P ∈ X.SS (deMul X.Ψ r X.p0 s), P x ≠ 0 := by sorry
