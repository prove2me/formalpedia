-- Prove2me | Theorems.hex_b2.hex_a2.Thm_GlobalTheory_Dict_DualMark_mem_of_dvd
-- name    : GlobalTheory.Dict.DualMark.mem_of_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:40:44.414533+00:00
-- url     : https://prove2.me/theorems/b2a29e9c-37b8-5d94-8016-03dca3b2a16a
-- title:
--   Dual Mark: mem of dvd
-- statement:
--   The Dual Mark construction uses the mem of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DualHalfLevelMarkingExistsAndMatch.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DualHalfLevelMarkingExistsAndMatch.lean#L77-L85

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Theorems.hex_74.hex_4a.Thm_GlobalTheory_LevelPairing_mem_of_dvd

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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
variable {R P A : Type} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
variable {s : R →+* R} {I J : Ideal R} {m : ℕ} {c : R} {B : LinearMap.BilinForm ℤ P} {C : LinearMap.BilinForm ℤ A}

theorem GlobalTheory.Dict.DualMark.mem_of_dvd (hm : m ≠ 0) (hmI : (m : R) ∈ I) (hss : ∀ a, s (s a) = a) (hs' : ∀ a ∈ J, s a ∈ I)
    (hc : c ∈ I) (hc1 : c - 1 ∈ J) (hB : Function.Bijective B)
    (aB : ∀ (a : R) x y, B (a • x) y = B x (s a • y)) {x : P}
    (h : ∀ y ∈ I • (⊤ : Submodule R P), (m : ℤ) ∣ B x y) : x ∈ I • (⊤ : Submodule R P) := by sorry
