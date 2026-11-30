-- Prove2me | Theorems.hex_51.hex_56.Thm_GlobalTheory_Dict_MarkMove_row_half
-- name    : GlobalTheory.Dict.MarkMove.row_half
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:24:54.124732+00:00
-- url     : https://prove2.me/theorems/515609d1-78d5-5089-90ad-38f898fa0ec0
-- title:
--   Mark Move: row half
-- statement:
--   The Mark Move construction uses the row half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CmHostUnitAddConjEqOne.lean#L266-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/CmHostUnitAddConjEqOne.lean#L266-L301

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostUnitAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkMove
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r g n : ℕ}

theorem GlobalTheory.Dict.MarkMove.row_half (l : Geo.Tor.Level H) {L : Lt E r} {N : ℕ} (hN : l.M ∣ N) {y y' : Fin r → E} (hL : y - y' ∈ L)
    (hy : ∃ j : ℕ, ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • y = (2 * N) • u)
    (hy' : ∃ j : ℕ, ∀ s ∈ l.Mb ^ j, ∃ u ∈ L, s • y' = (2 * N) • u) :
    ∃ u ∈ Mfr l • L, y = y' + (u + u) ∧ ∃ j : ℕ, ∃ u' ∈ L, l.M ^ j • u = N • u' := by sorry
