-- Prove2me | Theorems.hex_4b.hex_e9.Thm_GroundTheory_ProfCoh_resTensorIso_inv_comp_resFunctor_map_evalPairing
-- name    : GroundTheory.ProfCoh.resTensorIso_inv_comp_resFunctor_map_evalPairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:15.461488+00:00
-- url     : https://prove2.me/theorems/4be9ad42-6f8f-5705-92a3-dd132d29c401
-- title:
--   Prof Coh: res Tensor Iso inv comp res Functor map eval Pairing
-- statement:
--   The Prof Coh construction uses the res Tensor Iso inv comp res Functor map eval Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L312-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L312-L320

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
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
  [TotallyDisconnectedSpace G] {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [IsDiscreteRep D]

theorem GroundTheory.ProfCoh.resTensorIso_inv_comp_resFunctor_map_evalPairing (S : Subgroup G)
    (M : Rep.{u} (ULift.{u} ℤ) G) :
    (resTensorIso S.subtype M (dualRep D M)).inv ≫ (Rep.resFunctor S.subtype).map (evalPairing D M) =
      evalPairing (Rep.res S.subtype D) (Rep.res S.subtype M) := by sorry
