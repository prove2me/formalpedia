-- Prove2me | Theorems.hex_d7.hex_ef.Thm_GroundTheory_ProfCoh_tateCompactCupRes_tateCompactCohomologyResMap
-- name    : GroundTheory.ProfCoh.tateCompactCupRes_tateCompactCohomologyResMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:05.129467+00:00
-- url     : https://prove2.me/theorems/d7efd376-4841-5656-ada1-a3058a2547c6
-- title:
--   Prof Coh: tate Compact Cup Res tate Compact Cohomology Res Map
-- statement:
--   The Prof Coh construction uses the tate Compact Cup Res tate Compact Cohomology Res Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageNatural.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/DevissageNatural.lean#L113-L121

import Mathlib
import Definitions.hex_2f.hex_e3.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageDefs
import Definitions.hex_d7.hex_02.Def_GroundTheory_ProfiniteCohomology_RealPlaces_DevissageNatural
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
open CategoryTheory MonoidalCategory Limits GroundTheory.GroupCoh
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  {A A' B B' C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B]
  [IsDiscreteRep B'] [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.tateCompactCupRes_tateCompactCohomologyResMap (μ : A ⊗ B ⟶ C) (μ' : A' ⊗ B' ⟶ C)
    (g : A' ⟶ A) (f : B ⟶ B') (hμ : (g ⊗ₘ 𝟙 B) ≫ μ = (𝟙 A' ⊗ₘ f) ≫ μ') {r s n : ℕ}
    (h : r + s = n) (y : tateCompactCohomologyRes φ ψ A' r) (x : cohomology B s) :
    tateCompactCupRes φ ψ μ h ((tateCompactCohomologyResMap φ ψ g r).hom y) x =
      tateCompactCupRes φ ψ μ' h y ((cohomologyMap f s).hom x) := by sorry
