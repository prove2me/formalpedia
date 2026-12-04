-- Prove2me | Theorems.hex_d5.hex_30.Thm_GroundTheory_ProfCoh_compactDualityMap_coind
-- name    : GroundTheory.ProfCoh.compactDualityMap_coind
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:26.275362+00:00
-- url     : https://prove2.me/theorems/d530c66c-c789-5aaf-8a71-57b327850670
-- title:
--   Prof Coh: compact Duality Map coind
-- statement:
--   The Prof Coh construction uses the compact Duality Map coind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L154-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L154-L191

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
variable {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
variable {D}

theorem GroundTheory.ProfCoh.compactDualityMap_coind (hD : ∀ d : D, n • d = 0) (U : OpenSubgroup G)
    (t : compactCohomologyRes φ D 3 →+ ZMod n) {r s : ℕ} (h : r + s = 3)
    (x : cohomology (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n)) r)
    (y : compactCohomologyRes φ
      (dualRep D (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n))) s) :
    compactDualityMap φ D h t
        (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n)) x y =
      zmodCompactDualityMap φ D hD U h t ((shapiroMap U (zmodRep.{u} (U : Subgroup G) n) r).hom x)
        (coindDualCompactMap φ hD U s y) := by sorry
