-- Prove2me | Theorems.hex_ce.hex_a3.Thm_GlobalTheory_TorusPart_exists_polarised_extension_finite
-- name    : GlobalTheory.TorusPart.exists_polarised_extension_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:59:29.549632+00:00
-- url     : https://prove2.me/theorems/cea3a4ed-41b5-58b8-98f5-9ea36cae8905
-- title:
--   Torus Part: exists polarised extension finite
-- statement:
--   The Torus Part construction uses the exists polarised extension finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarisedExtensionFinite.lean#L26-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarisedExtensionFinite.lean#L26-L59

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_d7.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPartOfPulledActionStatement
import Definitions.hex_00.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiPolarizationFiniteExtensionStatement
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedExtensionFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
open GlobalTheory GlobalTheory.TorusPart

theorem GlobalTheory.TorusPart.exists_polarised_extension_finite : ∀ (O : Type) [CommRing O] [Module.Finite ℤ O] (c : O →+* O) (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (G : Over (Sp K)) [GrpObj G], IsSemiAbelian G → ∀ (i : OAct O G) (G' : Over (Sp Ω)) [GrpObj G']
    (i' : OAct O G') (φ : G'.left ⟶ G.left), IsActPull i' i (spMap (algebraMap K Ω)) φ → PolPart c i' →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K'), FiniteDimensional K K' ∧
      ∃ (G₂ : Over (Sp K')) (_ : GrpObj G₂) (i₂ : OAct O G₂) (φ₂ : G₂.left ⟶ G.left)
        (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X) (u₂ : splitTorus (Sp K') X ⟶ G₂)
        (P : Out.PolAV (Sp K')) (q₂ : G₂ ⟶ P.A) (j₂ : OAct O P.A),
        IsActPull i₂ i (spMap (algebraMap K K')) φ₂ ∧ IsMonHom u₂ ∧ IsKer u₂ q₂ ∧ (∀ a, i₂.act a ≫ q₂ = q₂ ≫ j₂.act a) ∧
        IsRosati c P j₂ := by sorry
