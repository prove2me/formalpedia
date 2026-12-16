-- Prove2me | Theorems.hex_a7.hex_5b.Thm_GlobalTheory_Mum_MulInt_prod_delta
-- name    : GlobalTheory.Mum.MulInt.prod_delta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:17:05.821831+00:00
-- url     : https://prove2.me/theorems/a75b5151-1c03-5f5b-a4c3-c27f4a418aaa
-- title:
--   Mul Int: prod delta
-- statement:
--   The Mul Int construction uses the prod delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultiplicationPullbackIntegralFamilyOdd.lean#L211-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultiplicationPullbackIntegralFamilyOdd.lean#L211-L223

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulSecK
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_5f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultiplicationPullbackIntegralFamilyOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.MulInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation GlobalTheory.FamPull
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)

theorem GlobalTheory.Mum.MulInt.prod_delta {F : Type} [Field F] [Algebra (FractionRing R) F] {T : Over (Spec (CommRingCat.of R))}
    (ρ : T ⟶ DegPre.BF D F) (k : ℕ) (α mu : D.X) {U : Type} [CommGroup U] (h : (T.left ⟶ D.P.A.left) → U) :
    ∏ i, h (ρ.left ≫ DegPre.deltaφ D F k α mu i) ^ DegPre.deltaε k i =
      h (ρ ≫ DegPre.prB D F).left ^ ((k : ℤ) - 1) * h (cP D T (α + k • mu) * (ρ ≫ DegPre.prB D F)).left *
        (h (cP D T (α + k • mu)).left)⁻¹ * h (1 : T ⟶ D.P.A).left *
      (h ((ρ ≫ DegPre.prB D F) * cP D T mu).left ^ ((k : ℤ) - 1) *
        h (cP D T α * ((ρ ≫ DegPre.prB D F) * cP D T mu)).left * (h (cP D T α).left)⁻¹ * h (1 : T ⟶ D.P.A).left)⁻¹ := by sorry
