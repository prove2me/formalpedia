-- Prove2me | Theorems.hex_cf.hex_5c.Thm_GlobalTheory_TraceOrth_sum_val
-- name    : GlobalTheory.TraceOrth.sum_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:45:02.327888+00:00
-- url     : https://prove2.me/theorems/cf5c2eb2-b62c-52b4-a053-646f73a11478
-- title:
--   Trace Orth: sum val
-- statement:
--   The Trace Orth construction uses the sum val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaTraceOrthogonality.lean#L388-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaTraceOrthogonality.lean#L388-L456

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {Y : Scheme.{0}} {x x' : Y ⟶ S}
  {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {Ψ' : (Over.mk x' ⊗ A).left ⟶ (Over.mk x ⊗ A).left}
variable {p : ℕ} {β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))}
  {β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2))}
  {Ψ₄ : (Over.mk x' ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {k : ℤ} {β₄ : LB.Gen (isoLB A L Ψ₄ k)}

theorem GlobalTheory.TraceOrth.sum_val [IsDomain Γ(Y, ⊤)] [IsCommMonObj A] (hA : IsAbelianScheme A) (h0 : IsPointed A Ψ)
    (h' : IsPointed A Ψ') (hc : Ψ' ≫ Ψ = Ψ₄)
    (hβ : β.IsGen) (hβ₀ : β₀.IsGen) {β₂ : LB.Gen (isoLB A L (Ψ' ≫ (mulT A (Over.mk x) p).left) k)}
    (h₂ : ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x' ⊗ A).left) (z : Z) (J), Good L.L z J →
      val β₂ r z J = val β₄ r z J * gam β β₀ (r ≫ Ψ') z J)
    {D : Type} [Group D] [Fintype D] (e : D →* (Over.mk x ⟶ A)) (he : ∀ d, e d ^ p = 1)
    (U : D → ThetaGrp A L.L k (Over.mk x')) (hU : ∀ d, IsDescLift A L _ k β₂ (U d))
    (hUe : ∀ d, (translT A (U d).pt).left ≫ Ψ' = Ψ' ≫ (translT A (e d)).left)
    {n : ℕ} {c : Fin n → (Over.mk x ⟶ A)} (hr : IsRepsModTors (transKer A Ψ) p c)
    (hnt : ∀ i, c i ^ p ≠ 1 → ∃ d, ¬ WeilIs A L.L ((p : ℤ) ^ 2) (e d) (c i) 1)
    {s : LB.Sec (LPow A L.L 1 (Over.mk x))} {s₁ : LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x))}
    {s₀ s' : LB.Sec (LPow A L.L 1 (Over.mk x'))} {s₄ : LB.Sec (LPow A L.L k (Over.mk x'))}
    (hs₁ : IsCarried A L _ _ β₀ s s₁) (hs₄ : IsCarried A L Ψ₄ k β₄ s₀ s₄) {a : Γ(Y, ⊤)}
    (ha : ∀ j, s'.f j = liftFun A (T := Over.mk x') _ a * s₀.f j)
    (htr : ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) (J), Good L.L z J →
      sv A L s' (r ≫ Ψ) z J = ∑ i, ((val β (r ≫ (translT A (c i)).left) z J)⁻¹).val *
        sv A L s₁ (r ≫ (translT A (c i)).left) z J)
    (F : D → LB.Sec (LPow A L.L k (Over.mk x'))) (hF : ∀ d, IsActOf A L.L k (U d) s₄ (F d)) :
    ∃ ζ : Γ(Y, ⊤)ˣ, ζ ^ p = 1 ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x' ⊗ A).left) (z : Z) (J), Good L.L z J →
        cf r z a * ∑ d, sv A L (F d) r z J = cf r z ((Fintype.card D : Γ(Y, ⊤)) * ζ.val) *
          (sv A L s (r ≫ Ψ' ≫ (mulT A (Over.mk x) p).left) z J * (val β₂ r z J).val) := by sorry
