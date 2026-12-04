-- Prove2me | Theorems.hex_6c.hex_5f.Thm_GlobalTheory_GalLift_rescale_abstract
-- name    : GlobalTheory.GalLift.rescale_abstract
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:04:38.965734+00:00
-- url     : https://prove2.me/theorems/6c5f12a5-5910-5d14-a43d-8b171bc2ce7a
-- title:
--   Gal Lift: rescale abstract
-- statement:
--   The Gal Lift construction uses the rescale abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L102-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjFormsRescale.lean#L102-L128

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GalLift
variable {K S V W W' : Type} [Field K] [AddCommGroup S] [Module K S] [AddCommGroup V] [Module K V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

theorem GlobalTheory.GalLift.rescale_abstract [StarRing K] {ι κ : Type} [Finite κ] (bS : Module.Basis ι K S) (b : Module.Basis κ K V)
    (τ σ : K →+* ℂ) (p : S → W) (c0 c0' : V →ₛₗ[τ] W) (pair : V →ₗ⋆[K] V →ₗ[K] K) (q : S → S → K)
    (e e' : S ≃ₗ[K] V) (h : ∀ i j, b.repr (e (bS i)) j ∈ Formalism.DivisionValues.cmMax K)
    (h' : ∀ i j, b.repr (e' (bS i)) j ∈ Formalism.DivisionValues.cmMax K)
    (hc : ∀ x, p x = c0 (e x)) (hc' : ∀ x, p x = c0' (e' x))
    (hq : ∀ x y, pair (e x) (e y) = q x y) (hq' : ∀ x y, pair (e' x) (e' y) = q x y)
    (hi' : LinearIndependent ℂ fun a => c0' (b a)) (c₁ : V →ₛₗ[σ] W')
    (hi : LinearIndependent ℂ fun a => c₁ (b a)) (hs : Submodule.span ℂ (Set.range fun a => c₁ (b a)) = ⊤)
    (hp : ∀ a a', inner ℂ (c₁ (b a)) (c₁ (b a')) = σ (pair (b a) (b a'))) :
    ∃ c₁' : V →ₛₗ[σ] W', (LinearIndependent ℂ fun a => c₁' (b a)) ∧
      Submodule.span ℂ (Set.range fun a => c₁' (b a)) = ⊤ ∧
      (∀ a a', inner ℂ (c₁' (b a)) (c₁' (b a')) = σ (pair (b a) (b a'))) ∧
      (∀ v', ∃ v, c0' v' = c0 v ∧ c₁ v' = c₁' v) ∧
      ∀ (r : V → V) (ρ : W → W) (ρ' : W' → W'), (∀ v, c0 (r v) = ρ (c0 v)) → (∀ v, c0' (r v) = ρ (c0' v)) →
        (∀ v, c₁ (r v) = ρ' (c₁ v)) → ∀ v, c₁' (r v) = ρ' (c₁' v) := by sorry
