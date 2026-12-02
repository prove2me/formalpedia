-- Prove2me | Theorems.hex_58.hex_7f.Thm_GlobalTheory_FJCheck_mem_SSgt_of_zero_on_dom
-- name    : GlobalTheory.FJCheck.mem_SSgt_of_zero_on_dom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:33:08.683553+00:00
-- url     : https://prove2.me/theorems/587f1ec0-9b42-519c-b332-de4ccd09d828
-- title:
--   FJCheck: mem SSgt of zero on dom
-- statement:
--   The FJCheck construction uses the mem SSgt of zero on dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/MemSSgtOfZeroOnDom.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/UpperHalfSurvey/MemSSgtOfZeroOnDom.lean#L84-L92

import Mathlib
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FJCheck
open ReciprocityTheory.ChartRestriction.G.FD NumberField MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.FJCheck.mem_SSgt_of_zero_on_dom (la : Wt X.Ψ r) (c : ℝ) {P : Frame X.Ψ r → ℂ}
    (h : ∀ x ∈ X.dom, P x = 0) : P ∈ X.SSgt la c := by sorry
