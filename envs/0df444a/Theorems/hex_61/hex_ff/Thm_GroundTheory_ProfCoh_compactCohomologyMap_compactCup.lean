-- Prove2me | Theorems.hex_61.hex_ff.Thm_GroundTheory_ProfCoh_compactCohomologyMap_compactCup
-- name    : GroundTheory.ProfCoh.compactCohomologyMap_compactCup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:46.179711+00:00
-- url     : https://prove2.me/theorems/61ffc372-0920-5330-a78a-10e0fa2d7083
-- title:
--   Prof Coh: compact Cohomology Map compact Cup
-- statement:
--   The Prof Coh construction uses the compact Cohomology Map compact Cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupNat.lean#L28-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseCupNat.lean#L28-L62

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

theorem GroundTheory.ProfCoh.compactCohomologyMap_compactCup (μ : A ⊗ B ⟶ C) (μᵥ : ∀ v, Aᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
    (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
      resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ μᵥ v)
    (g : C ⟶ C') (gᵥ : ∀ v, Cᵥ v ⟶ C'ᵥ v)
    (hg : ∀ v, c v ≫ gᵥ v = (Rep.resFunctor (φ v).toMonoidHom).map g ≫ c' v)
    (hμ' : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map (μ ≫ g) ≫ c' v =
      resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ (μᵥ v ≫ gᵥ v))
    {r s n : ℕ} (h : r + s = n) (x : compactCohomology φ A Aᵥ a r) (y : cohomology B s) :
    (compactCohomologyMap φ g gᵥ hg n).hom (compactCup φ μ μᵥ hμ h x y) =
      compactCup φ (μ ≫ g) (fun v => μᵥ v ≫ gᵥ v) hμ' h x y := by sorry
