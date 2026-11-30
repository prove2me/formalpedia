-- Prove2me | Theorems.hex_7f.hex_69.Thm_ChowFormCompatibility_chow_form_of_integral_version
-- name    : ChowFormCompatibility.chow_form_of_integral_version
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:26:03.644027+00:00
-- url     : https://prove2.me/theorems/7f69f5ad-d57e-5f76-b174-4bc8a5620069
-- title:
--   Chow Form Compatibility: chow form of integral version
-- statement:
--   The Chow Form Compatibility construction uses the chow form of integral version property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/ChowFormOfIntegralVersion.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/NefModelVolumes/ChowFormOfIntegralVersion.lean#L8-L13

import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_fe.hex_2c.Def_Development_WeilBound_CoreStatements_NefModelVolumes_ChowFormOfIntegralVersion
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

theorem ChowFormCompatibility.chow_form_of_integral_version : ∀ (k : Type) [Field k] (N e d : ℕ) (I : Ideal (MvPolynomial (Fin N) k)) (f : MvPolynomial (Fin (e + 1) × Fin N) k), GlobalTheory.ChowHt.IsChowFormInt I e d f → GroundTheory.Heights₂.Heights.IsChowForm I (e + 1) f := by sorry
