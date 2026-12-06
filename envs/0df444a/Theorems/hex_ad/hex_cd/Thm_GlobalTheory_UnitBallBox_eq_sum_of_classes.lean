-- Prove2me | Theorems.hex_ad.hex_cd.Thm_GlobalTheory_UnitBallBox_eq_sum_of_classes
-- name    : GlobalTheory.UnitBallBox.eq_sum_of_classes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:47:35.322285+00:00
-- url     : https://prove2.me/theorems/adcd818a-5237-56da-9e51-2567558158ed
-- title:
--   Unit Ball Box: eq sum of classes
-- statement:
--   The Unit Ball Box construction uses the eq sum of classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFamThrough.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFamThrough.lean#L52-L62

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_dc.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCSt
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsLeastOfDiscrete
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FamEqOnClassOfEq
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LinOfSval
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyMultilinearMapStatement
import Definitions.hex_4e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsBoxFamilyPowerDegreeStatement
import Definitions.hex_ff.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamThrough
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.UnitBallBox
variable {R : Type} [CommRing R] [IsDomain R] {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}

theorem GlobalTheory.UnitBallBox.eq_sum_of_classes (hG : GlobalFnsSt) {D : DegPre R} {N : Type} [Fintype N] (e : N → D.X)
    (he : ∀ χ : D.X, ∃! i, ∃ m : D.X, χ = e i + k • m) (S : Fam D F k) (T : N → Fam D F k)
    (h₁ : ∀ i jj, ((T i).s (e i)).f jj = (S.s (e i)).f jj)
    (h₀ : ∀ i β, (∀ mu, e i + k • mu ≠ β) → ∀ jj, ((T i).s β).f jj = 0) : S = ∑ i, T i := by sorry
