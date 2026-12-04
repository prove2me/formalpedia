-- Prove2me | Theorems.hex_68.hex_db.Thm_GlobalTheory_CompFun_const_on_component_of_closed
-- name    : GlobalTheory.CompFun.const_on_component_of_closed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:57:08.605601+00:00
-- url     : https://prove2.me/theorems/68db77c5-2da3-5f8b-b6dd-a7bd86c49c95
-- title:
--   Comp Fun: const on component of closed
-- statement:
--   The Comp Fun construction uses the const on component of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L91-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsWeightZeroSectionOfPeriodSpaceFunction.lean#L91-L132

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompFun
open GlobalTheory.CompIdem

theorem GlobalTheory.CompFun.const_on_component_of_closed {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] (σ : K →+* ℂ)
    {Y : Scheme.{0}} (s : Y ⟶ Sp K) [Smooth s] [QuasiCompact s]
    (h : ∀ (Z : irreducibleComponents Y) (x : Y.residueField (Z.2.1 : IsIrreducible Z.1).genericPoint),
      (Spec.preimage (Y.fromSpecResidueField _ ≫ s)).hom.IsIntegralElem x →
      x ∈ (Spec.preimage (Y.fromSpecResidueField _ ≫ s)).hom.range)
    (t : (Sp ℂ ⟶ Y) → ℕ)
    (ht : ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ Y)), IsOpen B →
      (∀ b ∈ B, y b ≫ s = spMap σ) → IsHolTo B y → ContinuousOn (fun b => t (y b)) B)
    (p q : Sp ℂ ⟶ Y) (hp : p ≫ s = spMap σ) (hq : q ≫ s = spMap σ)
    (hpq : p (IsLocalRing.closedPoint ℂ) ∈ connectedComponent (q (IsLocalRing.closedPoint ℂ))) : t p = t q := by sorry
