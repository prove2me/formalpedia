-- Prove2me | Theorems.hex_c6.hex_cd.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_compactCupRes
-- name    : GroundTheory.ProfCoh.compactCohomologyResMap_compactCupRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:28:13.409216+00:00
-- url     : https://prove2.me/theorems/c6cd8efa-cd62-5ec0-9fda-1d2ed2a51b02
-- title:
--   Prof Coh: compact Cohomology Res Map compact Cup Res
-- statement:
--   The Prof Coh construction uses the compact Cohomology Res Map compact Cup Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L40-L57

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {A B C C' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  [IsDiscreteRep C']

theorem GroundTheory.ProfCoh.compactCohomologyResMap_compactCupRes (μ : A ⊗ B ⟶ C) (ψ : C ⟶ C') {r s n : ℕ}
    (h : r + s = n) (y : compactCohomologyRes φ A r) (x : cohomology B s) :
    (compactCohomologyResMap φ ψ n).hom (compactCupRes φ μ h y x) =
      compactCupRes φ (μ ≫ ψ) h y x := by sorry
