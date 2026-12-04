-- Prove2me | Theorems.hex_d6.hex_08.Thm_GroundTheory_ProfCoh_compactCup_compactCohomologyMap
-- name    : GroundTheory.ProfCoh.compactCup_compactCohomologyMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:55.795743+00:00
-- url     : https://prove2.me/theorems/d608048b-8bc5-5fc5-bd3e-f76b0fdec5cc
-- title:
--   Prof Coh: compact Cup compact Cohomology Map
-- statement:
--   The Prof Coh construction uses the compact Cup compact Cohomology Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupNat.lean#L64-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupNat.lean#L64-L99

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_30.hex_80.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A A' B C C' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B] [IsDiscreteRep C]
  [IsDiscreteRep C'] {Aᵥ A'ᵥ Cᵥ C'ᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)]
  [∀ v, IsDiscreteRep (A'ᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)] [∀ v, IsDiscreteRep (C'ᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {a' : ∀ v, Rep.res (φ v).toMonoidHom A' ⟶ A'ᵥ v}
  {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v} {c' : ∀ v, Rep.res (φ v).toMonoidHom C' ⟶ C'ᵥ v}

theorem GroundTheory.ProfCoh.compactCup_compactCohomologyMap (g : A ⟶ A') (gᵥ : ∀ v, Aᵥ v ⟶ A'ᵥ v)
    (hg : ∀ v, a v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ a' v)
    (μ' : A' ⊗ B ⟶ C) (μ'ᵥ : ∀ v, A'ᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
    (hμ' : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ' ≫ c v =
      resTensorHom (φ v).toMonoidHom (a' v) (𝟙 _) ≫ μ'ᵥ v)
    (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map ((g ⊗ₘ 𝟙 B) ≫ μ') ≫ c v =
      resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ ((gᵥ v ⊗ₘ 𝟙 _) ≫ μ'ᵥ v))
    {r s n : ℕ} (h : r + s = n) (x : compactCohomology φ A Aᵥ a r) (y : cohomology B s) :
    compactCup φ μ' μ'ᵥ hμ' h ((compactCohomologyMap φ g gᵥ hg r).hom x) y =
      compactCup φ ((g ⊗ₘ 𝟙 B) ≫ μ') (fun v => (gᵥ v ⊗ₘ 𝟙 _) ≫ μ'ᵥ v) hμ h x y := by sorry
