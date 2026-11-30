-- Prove2me | Theorems.hex_d2.hex_49.Thm_GlobalTheory_T_exists_global_bound_of_period_class
-- name    : GlobalTheory.T.exists_global_bound_of_period_class
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:31:22.039927+00:00
-- url     : https://prove2.me/theorems/d249c5f0-a18a-55d8-aa4c-8381f08feb0a
-- title:
--   T: exists global bound of period class
-- statement:
--   The T construction uses the exists global bound of period class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalBoundOfPeriodClassStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalBoundOfPeriodClassStatement.lean#L14-L15

import Mathlib
import Definitions.hex_f8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalBoundOfPeriodClass
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_a7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalBoundOfPeriodClassStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_global_bound_of_period_class : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {B : Type} [CommRing B] {X : Scheme.{0}} {s : X ⟶ Sp B} {σ : B →+* Hol F.V} (K : Charts F), K.Rich → ∀ (r : Real K s σ) (f : Form s) (per : Λ →+ Hol F.V), r.coef.pull1 (Form.cl s f) = K.perCl per → ∃ (q : GlobalTheory.CatCoh.C0 K.Oc) (G : Tot I g → ℂ), GlobalTheory.CatCoh.d0 K.Oc q = (r.coef.pullbackOneCocycle f.1).1 - (K.perZ per).1 ∧ AnalyticOnNhd ℂ G {p | p.1 ∈ F.V} ∧ (∀ k, ∀ p ∈ K.W k, Hol.fn (W := K.W k) (q (K.triv k)) p = G p) ∧ ∀ (l : Λ) (p : Tot I g), p.1 ∈ F.V → G (F.shift l p) = G p + (per l).fn p.1 := by sorry
