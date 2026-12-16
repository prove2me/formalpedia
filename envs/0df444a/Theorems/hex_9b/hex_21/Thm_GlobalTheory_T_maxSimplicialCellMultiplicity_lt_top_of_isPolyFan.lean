-- Prove2me | Theorems.hex_9b.hex_21.Thm_GlobalTheory_T_maxSimplicialCellMultiplicity_lt_top_of_isPolyFan
-- name    : GlobalTheory.T.maxSimplicialCellMultiplicity_lt_top_of_isPolyFan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:05:07.528176+00:00
-- url     : https://prove2.me/theorems/9b21d69e-f7bf-5fe6-aa34-78fd7e698fc7
-- title:
--   T: max Simplicial Cell Multiplicity lt top of is Poly Fan
-- statement:
--   The T construction uses the max Simplicial Cell Multiplicity lt top of is Poly Fan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MaxSimplicialCellMultiplicityLtTopOfIsPolyFanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MaxSimplicialCellMultiplicityLtTopOfIsPolyFanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFan
import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.maxSimplicialCellMultiplicity_lt_top_of_isPolyFan : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (φ : InvFun (𝓞 E)), IsPolyFan H.bar q φ → maxMult H.bar q φ < ⊤ := by sorry
