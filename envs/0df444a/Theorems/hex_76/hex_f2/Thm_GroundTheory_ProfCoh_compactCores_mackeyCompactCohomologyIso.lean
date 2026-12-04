-- Prove2me | Theorems.hex_76.hex_f2.Thm_GroundTheory_ProfCoh_compactCores_mackeyCompactCohomologyIso
-- name    : GroundTheory.ProfCoh.compactCores_mackeyCompactCohomologyIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:25.209625+00:00
-- url     : https://prove2.me/theorems/76f25e5b-cab3-58d2-a1f4-ab1770129453
-- title:
--   Prof Coh: compact Cores mackey Compact Cohomology Iso
-- statement:
--   The Prof Coh construction uses the compact Cores mackey Compact Cohomology Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L79-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L79-L90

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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)

theorem GroundTheory.ProfCoh.compactCores_mackeyCompactCohomologyIso {k : Type u} [CommRing k] (V : OpenSubgroup G)
    (A : Rep.{u} k G) [IsDiscreteRep A] (m : ℕ)
    (w : compactCohomologyRes φ (Rep.coind (V : Subgroup G).subtype (Rep.res (V : Subgroup G).subtype A)) m) :
    (compactCores φ V A m).hom
        ((mackeyCompactCohomologyIso V φ (Rep.res (V : Subgroup G).subtype A) m).hom.hom w) =
      (compactCohomologyResMap φ (coindTrace (V : Subgroup G) A) m).hom w := by sorry
