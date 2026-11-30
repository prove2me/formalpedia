-- Prove2me | Theorems.hex_85.hex_cb.Thm_GlobalTheory_HolSecAlg_exists_glue
-- name    : GlobalTheory.HolSecAlg.exists_glue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:11.33897+00:00
-- url     : https://prove2.me/theorems/85cbb361-3cbd-4aec-8f11-a5fe96d37789
-- title:
--   Hol Sec Alg: exists glue
-- statement:
--   The Hol Sec Alg construction uses the exists glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAlgebraicSectionOfHolomorphicTheta.lean#L100-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsAlgebraicSectionOfHolomorphicTheta.lean#L100-L119

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAVStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotientStatement
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecLbPowDivNeZeroStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgebraicSectionOfHolomorphicTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HolSecAlg
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}

theorem GlobalTheory.HolSecAlg.exists_glue {X : Over (Sp ℂ)} [IsReduced X.left] [LocallyOfFiniteType X.hom] {E : Type}
    (e : E → (𝟙_ (Over (Sp ℂ)) ⟶ X)) (he : Function.Surjective e) (V : X.left.Opens) (ψ : E → ℂ)
    (h : ∀ p ∈ V, ∃ U : X.left.Opens, p ∈ U ∧ U ≤ V ∧ ∃ c : Γ(X.left, U),
      ∀ z, ⊤ ≤ (e z).left ⁻¹ᵁ U → valAt' (e z).left U c = ψ z) :
    ∃ c : Γ(X.left, V), ∀ z, ⊤ ≤ (e z).left ⁻¹ᵁ V → valAt' (e z).left V c = ψ z := by sorry
