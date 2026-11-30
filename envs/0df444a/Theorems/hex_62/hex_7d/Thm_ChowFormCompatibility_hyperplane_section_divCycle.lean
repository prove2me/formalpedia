-- Prove2me | Theorems.hex_62.hex_7d.Thm_ChowFormCompatibility_hyperplane_section_divCycle
-- name    : ChowFormCompatibility.hyperplane_section_divCycle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:25:57.235387+00:00
-- url     : https://prove2.me/theorems/627db15f-efb8-5ce5-9fd8-ae5a46d0f68d
-- title:
--   Chow Form Compatibility: hyperplane section div Cycle
-- statement:
--   The Chow Form Compatibility construction uses the hyperplane section div Cycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/HyperplaneSectionDivCycle.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/HyperplaneSectionDivCycle.lean#L22-L34

import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_85.hex_be.Def_Development_WeilBound_CoreStatements_NefModelVolumes_HyperplaneSectionDivCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open ChowFormCompatibility

theorem ChowFormCompatibility.hyperplane_section_divCycle : ∀ (k : Type) [Field k] (N B : ℕ) (P : Ideal (MvPolynomial (Fin N) k)) (u : Fin N → k) (f : MvPolynomial (Fin (B + 1) × Fin N) k), GlobalTheory.ChowHt.hyperplaneSection P u = GroundTheory.Heights₂.Heights.divCycle P u ∧ GlobalTheory.ChowHt.fixFirstBlock u f = GroundTheory.Heights₂.Heights.specFirst f u := by sorry
