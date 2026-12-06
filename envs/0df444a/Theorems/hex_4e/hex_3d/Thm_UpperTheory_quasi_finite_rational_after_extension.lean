-- Prove2me | Theorems.hex_4e.hex_3d.Thm_UpperTheory_quasi_finite_rational_after_extension
-- name    : UpperTheory.quasi_finite_rational_after_extension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:52:18.967093+00:00
-- url     : https://prove2.me/theorems/4e3d9692-3aef-5acb-95a7-85624517288a
-- title:
--   Upper Theory: quasi finite rational after extension
-- statement:
--   The Upper Theory construction uses the quasi finite rational after extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/QuasiFiniteRationalAfterExtension.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/QuasiFiniteRationalAfterExtension.lean#L66-L88

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_45.hex_da.Def_Development_AutomorphicArithmetic_DivisorFrames_QuasiFiniteRationalAfterExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart

theorem UpperTheory.quasi_finite_rational_after_extension :
    ∀ (S : Scheme.{0}) (n : ℕ) (Z : Fin n → Over S), (∀ m, QFin (Z m)) → ∀ (K : Type) [Field K] (x : Sp K ⟶ S),
        ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁), FiniteDimensional K K₁ ∧
          ∀ m, RatOver (Z m) (spMap (algebraMap K K₁) ≫ x) := by sorry
