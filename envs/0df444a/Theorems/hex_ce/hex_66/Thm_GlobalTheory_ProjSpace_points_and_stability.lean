-- Prove2me | Theorems.hex_ce.hex_66.Thm_GlobalTheory_ProjSpace_points_and_stability
-- name    : GlobalTheory.ProjSpace.points_and_stability
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:15:43.986872+00:00
-- url     : https://prove2.me/theorems/ce66c98f-3172-5ad3-9b51-ec3daa02127a
-- title:
--   Proj Space: points and stability
-- statement:
--   The Proj Space construction uses the points and stability property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L688-L727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L688-L727

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))
variable (R N)

theorem GlobalTheory.ProjSpace.points_and_stability :
    (∀ (A : Type) [CommRing A] [Algebra R A],
      (∀ (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤),
        pt (algebraMap R A) v hv ≫ PSpace.str R N = spMap (algebraMap R A) ∧
        (∀ i, pt (algebraMap R A) v hv ⁻¹ᵁ chart R N i = PrimeSpectrum.basicOpen (v i)) ∧
        (∀ (B : Type) [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B), ∃ h : Ideal.span (Set.range (ψ ∘ v)) = ⊤,
          spMap (ψ : A →+* B) ≫ pt (algebraMap R A) v hv = pt (algebraMap R B) (ψ ∘ v) h) ∧
        ∀ (w : Fin (N + 1) → A) (hw : Ideal.span (Set.range w) = ⊤),
          pt (algebraMap R A) v hv = pt (algebraMap R A) w hw ↔ ∃ u : Aˣ, w = u • v) ∧
      ((IsLocalRing A ∨ Subsingleton (CommRing.Pic A)) → ∀ φ : Sp A ⟶ PSpace R N,
        φ ≫ PSpace.str R N = spMap (algebraMap R A) →
          ∃ (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤), φ = pt (algebraMap R A) v hv)) ∧
    (∀ (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
      (c : R →+* V) (φ : Sp K ⟶ PSpace R N), φ ≫ PSpace.str R N = spMap ((algebraMap V K).comp c) →
        (∃ (w : Fin (N + 1) → V) (hw : Ideal.span (Set.range w) = ⊤), (∃ i, w i = 1) ∧
          spMap (algebraMap V K) ≫ pt c w hw = φ) ∧
        ∃! ψ : Sp V ⟶ PSpace R N, ψ ≫ PSpace.str R N = spMap c ∧ spMap (algebraMap V K) ≫ ψ = φ) ∧
    (∀ (R' : Type) [CommRing R'] (c : R →+* R') (Y : Scheme.{0}) (f : Y ⟶ Sp R),
      IsProjOver f → IsProjOver (pullback.snd f (spMap c))) ∧
    (∀ (Y Z : Scheme.{0}) (g : Z ⟶ Y) (f : Y ⟶ Sp R), IsClosedImmersion g → IsProjOver f → IsProjOver (g ≫ f)) ∧
    (∀ (ι : Type) [Finite ι] (T : ι → Scheme.{0}) (f : ∀ i, T i ⟶ Sp R),
      (∀ i, IsProjOver (f i)) → IsProjOver (Sigma.desc f)) ∧
    (∀ (Y Z : Scheme.{0}) (f : Y ⟶ Sp R) (g : Z ⟶ Sp R),
      IsProjOver f → IsProjOver g → IsProjOver (pullback.fst f g ≫ f)) ∧
    ∀ I : HomogeneousIdeal (grading R N), IsClosedImmersion (vPlusι I) ∧
      Set.range (vPlusι I) = ProjectiveSpectrum.zeroLocus (grading R N) I ∧
      ∀ (A : Type) [CommRing A] (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤),
        (∃ ψ : Sp A ⟶ VPlus I, ψ ≫ vPlusι I = pt c v hv) ↔ ∀ f ∈ I, eval₂ c v f = 0 := by sorry
