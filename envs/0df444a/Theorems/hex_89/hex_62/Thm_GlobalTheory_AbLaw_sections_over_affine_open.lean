-- Prove2me | Theorems.hex_89.hex_62.Thm_GlobalTheory_AbLaw_sections_over_affine_open
-- name    : GlobalTheory.AbLaw.sections_over_affine_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:57.56342+00:00
-- url     : https://prove2.me/theorems/89622bc4-30d6-5393-9f5e-2729c154f809
-- title:
--   Ab Law: sections over affine open
-- statement:
--   The Ab Law construction uses the sections over affine open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L394-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/IsLocalizedModuleResBasicOpenOfQcqs.lean#L394-L418

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.AbLaw.sections_over_affine_open {X : Scheme.{0}} {M : LB X} (hM : M.IsLB) :
    (∀ V : X.Opens, IsCompact (V : Set X) → IsQuasiSeparated (V : Set X) → ∀ a : Γ(X, V),
      IsLocalizedModule.Away a (SecOn.resBasicOpen M a)) ∧
    (∀ V : X.Opens, IsAffineOpen V → ∀ a : Γ(X, V),
      IsLocalizedModule.Away a (SecOn.resBasicOpen M a)) ∧
    (∀ V : X.Opens, IsAffineOpen V → Module.Invertible Γ(X, V) (SecOn M V) ∧
      Module.FinitePresentation Γ(X, V) (SecOn M V) ∧ Module.Projective Γ(X, V) (SecOn M V)) ∧
    (∀ (R : Type) [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)), Flat f →
      ∀ V : X.Opens, IsAffineOpen V → Module.Flat R (SecOnR f M V)) ∧
    (∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (X' : Scheme.{0}) (π : X' ⟶ X)
      (f : X ⟶ Spec (CommRingCat.of R)) (f' : X' ⟶ Spec (CommRingCat.of R'))
      (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (V : X.Opens),
      IsAffineOpen V → Function.Bijective (SecOnR.baseChangeHom M H.w V (π ⁻¹ᵁ V) le_rfl)) ∧
    (∀ (R R' : Type) [CommRing R] [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
      (f : X ⟶ Spec (CommRingCat.of R)) (f' : X' ⟶ Spec (CommRingCat.of R'))
      (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
      (κ : Type) [LinearOrder κ] [Finite κ] (D : κ → X.Opens),
      (∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i)) →
        IsIso (cechLBBaseChange M D H.w)) := by sorry
