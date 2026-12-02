-- Prove2me | Theorems.hex_83.hex_81.Thm_GroundTheory_ProfCoh_compactCup_eq_compactCupRight
-- name    : GroundTheory.ProfCoh.compactCup_eq_compactCupRight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:09:01.569653+00:00
-- url     : https://prove2.me/theorems/8381ecb6-bf7c-58bf-bf65-667289e7c161
-- title:
--   Prof Coh: compact Cup eq compact Cup Right
-- statement:
--   The Prof Coh construction uses the compact Cup eq compact Cup Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CompactCupEqCompactCupRight.lean#L122-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CompactCupEqCompactCupRight.lean#L122-L140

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

theorem GroundTheory.ProfCoh.compactCup_eq_compactCupRight (hL : ∀ v, μᵥ v = (𝟙 _ ⊗ₘ b v) ≫ μᵥ'' v)
    (hR : ∀ v, μᵥ' v = (a v ⊗ₘ 𝟙 _) ≫ μᵥ'' v) {r s n : ℕ} (h : r + s = n)
    (x : compactCohomology φ A Aᵥ a r) (y : compactCohomology φ B Bᵥ b s) :
    compactCup φ μ μᵥ hμ h x ((compactToGlobal φ B Bᵥ b s).hom y) =
      compactCupRight φ μ μᵥ' hμ' h ((compactToGlobal φ A Aᵥ a r).hom x) y := by sorry
