-- Prove2me | Theorems.hex_4b.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_GenWeilModel_not_of_all
-- name    : GlobalTheory.CompanionTheory.Ar.GenWeilModel.not_of_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:17:12.487042+00:00
-- url     : https://prove2.me/theorems/4bf84a9c-49e9-553c-bf3e-f85a22a5b81b
-- title:
--   Gen Weil Model: not of all
-- statement:
--   The Gen Weil Model construction uses the not of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsOfPolAV.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsOfPolAV.lean#L28-L38

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Definitions.hex_5c.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_WeilIsUniqueOfLocal
import Definitions.hex_1c.hex_4c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsOfPolAV
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GenWeilModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.GenWeilModel.not_of_all {G : Over X} [GrpObj G] {L : LB G.left} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {n : ℕ}
    (hL : ∀ (T : Over X) (x y : T ⟶ G) (c : Γ(T.left, ⊤)ˣ), WeilIs G L n x y c)
    (e : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ) : ¬ GenWeil G L ξ n e := by sorry
