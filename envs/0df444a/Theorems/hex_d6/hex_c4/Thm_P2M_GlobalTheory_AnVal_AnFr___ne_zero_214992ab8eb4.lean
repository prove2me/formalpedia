-- Prove2me | Theorems.hex_d6.hex_c4.Thm_P2M_GlobalTheory_AnVal_AnFr___ne_zero_214992ab8eb4
-- name    : P2M_GlobalTheory_AnVal_AnFr___ne_zero_214992ab8eb4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T04:39:01.036597+00:00
-- url     : https://prove2.me/theorems/d6c43a5d-121c-59dc-91cb-9ced0360696f
-- title:
--   P2 M Global Theory An Val An Fr   ne zero 214992ab8eb4: P2 M Global Theory An Val An Fr   ne zero 214992ab8eb4
-- statement:
--   The P2 M Global Theory An Val An Fr   ne zero 214992ab8eb4 construction uses the P2 M Global Theory An Val An Fr   ne zero 214992ab8eb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/AppellHumbertFrameSemicharacter.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/AppellHumbertFrameSemicharacter.lean#L81-L84

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_42.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppellHumbertFrameSemicharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnVal
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {x0 : Sp ℂ ⟶ S} {g : ℕ} (Φ : AnFr A L x0 g)

theorem P2M_GlobalTheory_AnVal_AnFr___ne_zero_214992ab8eb4 {a : Fin g → ℂ} (ha : a ∈ Φ.lat) : Φ.χ a ≠ 0 := by sorry

alias «GlobalTheory».«AnVal».«AnFr».«χ_ne_zero» := P2M_GlobalTheory_AnVal_AnFr___ne_zero_214992ab8eb4
