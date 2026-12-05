-- Prove2me | Theorems.hex_aa.hex_40.Thm_GlobalTheory_T_exists_section_nonzero_chart_of_effective_class
-- name    : GlobalTheory.T.exists_section_nonzero_chart_of_effective_class
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:30:01.752526+00:00
-- url     : https://prove2.me/theorems/aa4002de-38bf-5db6-9c01-d256c9a42b36
-- title:
--   T: exists section nonzero chart of effective class
-- statement:
--   The T construction uses the exists section nonzero chart of effective class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionNonzeroChartOfEffectiveClassStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionNonzeroChartOfEffectiveClassStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroChartOfEffectiveClass
import Mathlib
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffOfSec
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroChartOfEffectiveClassStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_section_nonzero_chart_of_effective_class : ∀ {X : Scheme.{0}} (N : LB X) (hN : N.IsLB), GlobalTheory.EffBound.Eff (GlobalTheory.CechPic.cls N hN) → ∃ (σ : LB.Sec N) (j : N.ι), σ.f j ≠ 0 := by sorry
