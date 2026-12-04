-- Prove2me | Theorems.hex_8e.hex_b0.Thm_GlobalTheory_ThetaTrace_isThetaTrace_iff
-- name    : GlobalTheory.ThetaTrace.isThetaTrace_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:22:39.284184+00:00
-- url     : https://prove2.me/theorems/8eb07e99-1688-5123-8934-fd1ee7509f1e
-- title:
--   Theta Trace: is Theta Trace iff
-- statement:
--   The Theta Trace construction uses the is Theta Trace iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsPointedOfIsHkIsog.lean#L227-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsPointedOfIsHkIsog.lean#L227-L251

import Mathlib
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_b9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftExistsUniqueGlobal
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open GlobalTheory GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}

theorem GlobalTheory.ThetaTrace.isThetaTrace_iff {p : ℕ} {s : LB.Sec (LPow A L.L 1 (Over.mk x))} :
    IsThetaTrace A L Ψ p s s' ↔
      ∃ (β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))) (s₁ : LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x)))
        (n : ℕ) (c : Fin n → (Over.mk x ⟶ A)),
        IsRigIso A L Ψ _ β ∧ IsMulPull A L p s s₁ ∧ IsRepsModTors (transKer A Ψ) p c ∧
        ∀ (Z : Scheme.{0}) (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) (J), Good L.L z J →
          sv A L s' (r ≫ Ψ) z J = ∑ i, ((val β (r ≫ (translT A (c i)).left) z J)⁻¹).val *
            sv A L s₁ (r ≫ (translT A (c i)).left) z J := by sorry
