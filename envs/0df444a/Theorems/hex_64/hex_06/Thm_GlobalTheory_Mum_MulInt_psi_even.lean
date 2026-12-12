-- Prove2me | Theorems.hex_64.hex_06.Thm_GlobalTheory_Mum_MulInt_psi_even
-- name    : GlobalTheory.Mum.MulInt.psi_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:07.664848+00:00
-- url     : https://prove2.me/theorems/64067b73-ba9b-5ff2-b0b4-b753494deecc
-- title:
--   Mul Int: psi even
-- statement:
--   The Mul Int construction uses the psi even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultiplicationPullbackIntegralFamilyOdd.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultiplicationPullbackIntegralFamilyOdd.lean#L70-L78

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
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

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
variable {D} {F : Type} [Field F] [Algebra (FractionRing R) F] {T : Over (Spec (CommRingCat.of R))}
  (σ : T ⟶ TF (R := R) F) {z : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J)
include hJ

theorem GlobalTheory.Mum.MulInt.psi_even (hE : D.PsiEven) (χ : D.X) :
    val (D.psi (-χ)) (σ.left ≫ jFK (R := R) F) z J * val D.sym (cP D T χ).left z J =
      val (D.psi χ) (σ.left ≫ jFK (R := R) F) z J := by sorry
