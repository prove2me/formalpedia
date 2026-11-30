-- Prove2me | Theorems.hex_58.hex_5f.Thm_GroundTheory_ProfCoh_tateCompactCohomology_eq_zero_of_surjective_of_injective
-- name    : GroundTheory.ProfCoh.tateCompactCohomology_eq_zero_of_surjective_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:33:42.76075+00:00
-- url     : https://prove2.me/theorems/585f1de2-d053-54c2-946a-27e559b07fb9
-- title:
--   Prof Coh: tate Compact Cohomology eq zero of surjective of injective
-- statement:
--   The Prof Coh construction uses the tate Compact Cohomology eq zero of surjective of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/VanishingCriterion.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/VanishingCriterion.lean#L26-L38

import Mathlib
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
variable (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
  (Aᵣ : ∀ w, Rep.{u} k (F w)) [∀ w, IsDiscreteRep (Aᵣ w)]
  (ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w)

theorem GroundTheory.ProfCoh.tateCompactCohomology_eq_zero_of_surjective_of_injective (n : ℕ)
    (hs : Function.Surjective (tateGlobalToLocal φ ψ A Aᵥ a Aᵣ ar (n + 1)).hom)
    (hi : Function.Injective (tateGlobalToLocal φ ψ A Aᵥ a Aᵣ ar (n + 2)).hom)
    (x : tateCompactCohomology φ ψ A Aᵥ a Aᵣ ar (n + 2)) : x = 0 := by sorry
