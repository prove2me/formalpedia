-- Prove2me | Theorems.hex_b5.hex_e9.Thm_GroundTheory_ProfCoh_compactCup_localToCompact
-- name    : GroundTheory.ProfCoh.compactCup_localToCompact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:09:15.961952+00:00
-- url     : https://prove2.me/theorems/b5e985ca-d283-5c32-b7f3-0c2b2fc68e36
-- title:
--   Prof Coh: compact Cup local To Compact
-- statement:
--   The Prof Coh construction uses the compact Cup local To Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CompactCupEqCompactCupRight.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/CompactCupEqCompactCupRight.lean#L44-L67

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
  {Aᵥ Cᵥ : ∀ v, Rep.{u} k (H v)} [∀ v, IsDiscreteRep (Aᵥ v)] [∀ v, IsDiscreteRep (Cᵥ v)]
  {a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v} {c : ∀ v, Rep.res (φ v).toMonoidHom C ⟶ Cᵥ v}
variable (μ : A ⊗ B ⟶ C) (μᵥ : ∀ v, Aᵥ v ⊗ Rep.res (φ v).toMonoidHom B ⟶ Cᵥ v)
  (hμ : ∀ v, (Rep.resFunctor (φ v).toMonoidHom).map μ ≫ c v =
    resTensorHom (φ v).toMonoidHom (a v) (𝟙 _) ≫ μᵥ v)

theorem GroundTheory.ProfCoh.compactCup_localToCompact {r s n : ℕ} (h : r + s = n) (h' : r + 1 + s = n + 1)
    (ξ : ∀ v, cohomology (Aᵥ v) r) (z : cohomology B s) :
    compactCup φ μ μᵥ hμ h' ((localToCompact φ A Aᵥ a r).hom ξ) z =
      (localToCompact φ C Cᵥ c n).hom (fun v => cupPairing (μᵥ v) h (ξ v)
        ((cohomologyMapAlong (φ v).toMonoidHom (continuous_toMonoidHom (φ v)) (𝟙 _) s).hom z)) := by sorry
