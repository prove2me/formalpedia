-- Prove2me | Theorems.hex_aa.hex_31.Thm_P2M_GlobalTheory_T_finite_maximal_ideals_containing_natCast__6231199b20ec
-- name    : P2M_GlobalTheory_T_finite_maximal_ideals_containing_natCast__6231199b20ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:27:52.461573+00:00
-- url     : https://prove2.me/theorems/aa31cb90-5153-58bd-b78a-d06c7b16b421
-- title:
--   P2 M Global Theory T finite maximal ideals containing nat Cast  6231199b20ec: P2 M Global Theory T finite maximal ideals containing nat Cast  6231199b20ec
-- statement:
--   The P2 M Global Theory T finite maximal ideals containing nat Cast  6231199b20ec construction uses the P2 M Global Theory T finite maximal ideals containing nat Cast  6231199b20ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMaximalIdealsContainingNatCastStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMaximalIdealsContainingNatCastStatement.lean#L11-L13

import Mathlib
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalIdealsContainingNatCast
import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_d3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalIdealsContainingNatCastStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finite_maximal_ideals_containing_natCast__6231199b20ec : ∀ {E : Type} [Field E] [NumberField E] (n : ℕ) (hn : 0 < n),
    {𝔮 : Ideal (𝓞 E) | 𝔮.IsMaximal ∧ (n : 𝓞 E) ∈ 𝔮}.Finite := by sorry

alias «GlobalTheory».«T».«finite_maximal_ideals_containing_natCast'» := P2M_GlobalTheory_T_finite_maximal_ideals_containing_natCast__6231199b20ec
