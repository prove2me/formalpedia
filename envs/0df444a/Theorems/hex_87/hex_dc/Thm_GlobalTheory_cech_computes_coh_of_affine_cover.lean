-- Prove2me | Theorems.hex_87.hex_dc.Thm_GlobalTheory_cech_computes_coh_of_affine_cover
-- name    : GlobalTheory.cech_computes_coh_of_affine_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:13.972149+00:00
-- url     : https://prove2.me/theorems/87dcba7d-829c-5e9a-99dd-b2ca3077ddaa
-- title:
--   Global Theory: cech computes coh of affine cover
-- statement:
--   The Global Theory construction uses the cech computes coh of affine cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L348-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CechModulesFunctorShortExactOfIsAffineOpen.lean#L348-L420

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
attribute [local instance] Abelian.hasFiniteBiproducts
open DirectSum

theorem GlobalTheory.cech_computes_coh_of_affine_cover (X : Scheme.{u}) (R : Type v) [CommRing R]
    [Algebra R Γ(X, ⊤)] :
    ((X.IsSeparated ∨ IsAffineHom (pullback.diagonal (terminal.from X))) →
      ∀ (ι : Type) (U : ι → X.Opens), (∀ i, IsAffineOpen (U i)) →
        ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) ∧
    (∀ (ι : Type) [LinearOrder ι] [Fintype ι] (U : ι → X.Opens), ⨆ i, U i = ⊤ →
      (∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) →
      (∃ e : ∀ (F : X.Modules) [F.IsQuasicoherent] (n : ℕ), cechH R F ⊤ U n ≃ₗ[R] coh F n,
        (∀ (F : X.Modules) [F.IsQuasicoherent] (x : sectionsOn F ⊤),
          e F 0 (toCechH R F ⊤ U x) = (cohOn.zeroEquiv R F ⊤).symm x) ∧
        (∀ (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) (n : ℕ)
          (x : cechH R F ⊤ U n),
          e G n ((cechHMap R ⊤ U φ n).hom x) = cohOn.map R φ ⊤ n (e F n x)) ∧
        ∀ (S : ShortComplex X.Modules) (hS : S.ShortExact) [S.X₁.IsQuasicoherent]
          [S.X₃.IsQuasicoherent], ∃ h : (S.map (cechModulesFunctor R ⊤ U)).ShortExact,
            ∀ (n : ℕ) (x : cechH R S.X₃ ⊤ U n),
              e S.X₁ (n + 1) ((h.δ n (n + 1) rfl).hom x) = cohOn.δ R hS ⊤ n (e S.X₃ n x)) ∧
      (∀ (F : X.Modules) [F.IsQuasicoherent] (n : ℕ), Fintype.card ι ≤ n →
        Subsingleton (coh F n)) ∧
      ∀ (κ : Type u) [DecidableEq κ] (F : κ → X.Modules) [∀ k, (F k).IsQuasicoherent] (n : ℕ),
        ∃ e : (⨁ k, coh (F k) n) ≃ₗ[R] coh (∐ F) n, ∀ k x,
          e (DirectSum.lof R κ (fun k => coh (F k) n) k x) = cohOn.map R (Sigma.ι F k) ⊤ n x) ∧
    (IsAffine X → ∀ (S : ShortComplex X.Modules) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent]
      [S.X₃.IsQuasicoherent],
      (S.Exact → Function.Exact (sectionsOn.map R S.f ⊤) (sectionsOn.map R S.g ⊤)) ∧
      (S.ShortExact → Function.Injective (sectionsOn.map R S.f ⊤) ∧
        Function.Exact (sectionsOn.map R S.f ⊤) (sectionsOn.map R S.g ⊤) ∧
        Function.Surjective (sectionsOn.map R S.g ⊤))) ∧
    (∀ (Y : Scheme.{u}) (f : Y ⟶ X) [Algebra R Γ(Y, ⊤)],
      (∀ r, f.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r) →
      (IsAffineHom f ∨ IsFinite f ∨ IsClosedImmersion f) →
      ∃ e : ∀ (G : Y.Modules) [G.IsQuasicoherent] (n : ℕ),
          coh ((Scheme.Modules.pushforward f).obj G) n ≃ₗ[R] coh G n,
        (∀ (G : Y.Modules) [G.IsQuasicoherent] (x : coh ((Scheme.Modules.pushforward f).obj G) 0),
          coh.zeroEquiv G (e G 0 x) = coh.zeroEquiv ((Scheme.Modules.pushforward f).obj G) x) ∧
        ∀ (G G' : Y.Modules) [G.IsQuasicoherent] [G'.IsQuasicoherent] (s : G ⟶ G') (n : ℕ)
          (x : coh ((Scheme.Modules.pushforward f).obj G) n),
          e G' n (cohOn.map R ((Scheme.Modules.pushforward f).map s) ⊤ n x) =
            cohOn.map R s ⊤ n (e G n x)) ∧
    (∀ (κ : Type u) [Finite κ] (F : κ → X.Modules) (n : ℕ),
      ∃ e : coh (biproduct F) n ≃ₗ[R] ∀ k, coh (F k) n,
        ∀ x k, e x k = cohOn.map R (biproduct.π F k) ⊤ n x) ∧
    (∀ (κ : Type w) (U : κ → X.Opens), ⨆ i, U i = ⊤ →
      (Pairwise fun i j => Disjoint (U i) (U j)) → ∀ (F : X.Modules) (n : ℕ),
      (∃ e : coh F n ≃ₗ[R] ∀ i, cohOn F (U i) n, ∀ x i, e x i = cohOn.res R F le_top n x) ∧
      ∀ [∀ i, Algebra R Γ(U i, ⊤)],
        ∀ hU : ∀ i r, (U i).ι.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(U i, ⊤) r,
        ∃ e : coh F n ≃ₗ[R] ∀ i, coh (F.restrict (U i).ι) n, ∀ x i, e x i =
          cohOn.pull (σ := RingHom.id R) (hU i) (G := F.restrict (U i).ι)
            ((Scheme.Modules.restrictAdjunction (U i).ι).unit.app F) (V := ⊤) (W := ⊤)
            le_top n x) := by sorry
