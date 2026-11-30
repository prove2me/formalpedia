-- Prove2me | Theorems.hex_9b.hex_b0.Thm_GlobalTheory_Dict_FrameSign_comp_psum
-- name    : GlobalTheory.Dict.FrameSign.comp_psum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:47:24.196651+00:00
-- url     : https://prove2.me/theorems/9bb094c0-93f8-5251-b46c-2dd5404c0d10
-- title:
--   Frame Sign: comp psum
-- statement:
--   The Frame Sign construction uses the comp psum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnalyticFibrePrincipalBundleSignEq.lean#L131-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnalyticFibrePrincipalBundleSignEq.lean#L131-L149

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_79.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibrePrincipalBundleSignEq
import Theorems.hex_b1.hex_36.Thm_GlobalTheory_CubeValues_comp_psum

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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.FrameSign
open GlobalTheory.CubeValues GlobalTheory.SelfCube

theorem GlobalTheory.Dict.FrameSign.comp_psum {S : Scheme.{0}} {G T T' : Over S} [GrpObj G] {V : Type} [AddCommGroup V]
    (ex : V → (T' ⟶ G)) (h0 : ex 0 = 1) (hadd : ∀ z w, ex (z + w) = ex z * ex w) (q : T' ⟶ T) {n : ℕ}
    (y : Fin n → (T ⟶ G)) (w : Fin n → V) (h : ∀ k, q ≫ y k = ex (w k)) (I : Finset (Fin n)) :
    q ≫ psum G y I = ex (∑ a ∈ I, w a) := by sorry
