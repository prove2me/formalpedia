-- Prove2me | Theorems.hex_9a.hex_b6.Thm_P2M_GroundTheory_ProfCoh_cupCochain_tensorHom_eq__ec619f25ac29
-- name    : P2M_GroundTheory_ProfCoh_cupCochain_tensorHom_eq__ec619f25ac29
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:09:01.639288+00:00
-- url     : https://prove2.me/theorems/9ab6fd35-7aac-5572-83d6-4db49f6242d0
-- title:
--   P2 M Ground Theory Prof Coh cup Cochain tensor Hom eq  ec619f25ac29: P2 M Ground Theory Prof Coh cup Cochain tensor Hom eq  ec619f25ac29
-- statement:
--   The P2 M Ground Theory Prof Coh cup Cochain tensor Hom eq  ec619f25ac29 construction uses the P2 M Ground Theory Prof Coh cup Cochain tensor Hom eq  ec619f25ac29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CompactCupEqCompactCupRight.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CompactCupEqCompactCupRight.lean#L115-L120

import Mathlib
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Definitions.hex_56.hex_e9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeSymmetry
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  {Aᵥ Bᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Bᵥ v)]
  [∀ v, IsDiscreteRep (Cᵥ v)] {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v}
  {b : ∀ v, Rep.res (φ v).toMonoidHom B ⟶ Bᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
  (μ : A ⊗ B ⟶ C) (μᵥ : ∀ v, Aᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
  (μᵥ' : ∀ v, Rep.res (φ v).toMonoidHom A ⊗ Bᵥ v ⟶ Cᵥ v) (μᵥ'' : ∀ v, Aᵥ v ⊗ Bᵥ v ⟶ Cᵥ v)
  (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
    resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ μᵥ v)
  (hμ' : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
    resTensorHom (φ v).toMonoidHom (𝟙 _) (b v) ≫ μᵥ' v)

theorem P2M_GroundTheory_ProfCoh_cupCochain_tensorHom_eq__ec619f25ac29 {K : Type u} [Group K] {X X' Y Z : Rep.{u} k K}
    (ν : X ⊗ Y ⟶ Z) (ν' : X' ⊗ Y ⟶ Z) (α : X ⟶ X') (hν : ν = (α ⊗ₘ 𝟙 Y) ≫ ν') {r s n : ℕ}
    (h : r + s = n) (f : (Fin r → K) → X) (g : (Fin s → K) → Y) (σ : Fin n → K) :
    ν.hom (cupCochain h f g σ) = ν'.hom (cupCochain h (fun τ => α.hom (f τ)) g σ) := by sorry

alias «GroundTheory».«ProfCoh».«cupCochain_tensorHom_eq'» := P2M_GroundTheory_ProfCoh_cupCochain_tensorHom_eq__ec619f25ac29
