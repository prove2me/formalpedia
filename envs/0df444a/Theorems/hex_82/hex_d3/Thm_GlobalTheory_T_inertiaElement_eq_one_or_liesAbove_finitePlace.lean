-- Prove2me | Theorems.hex_82.hex_d3.Thm_GlobalTheory_T_inertiaElement_eq_one_or_liesAbove_finitePlace
-- name    : GlobalTheory.T.inertiaElement_eq_one_or_liesAbove_finitePlace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:09:51.940157+00:00
-- url     : https://prove2.me/theorems/82d30c44-3f94-46c1-a549-be28164415f5
-- title:
--   T: inertia Element eq one or lies Above finite Place
-- statement:
--   The T construction uses the inertia Element eq one or lies Above finite Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertiaElementEqOneOrLiesAboveFinitePlaceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InertiaElementEqOneOrLiesAboveFinitePlaceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_0c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.HilbertClassField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inertiaElement_eq_one_or_liesAbove_finitePlace : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω), ReciprocityTheory.ChartRestriction.L1.InertiaEl A g → g = 1 ∨ ∃ v : HeightOneSpectrum (𝓞 E), LiesAbove A v := by sorry
