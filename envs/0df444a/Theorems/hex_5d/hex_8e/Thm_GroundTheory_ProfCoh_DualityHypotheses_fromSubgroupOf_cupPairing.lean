-- Prove2me | Theorems.hex_5d.hex_8e.Thm_GroundTheory_ProfCoh_DualityHypotheses_fromSubgroupOf_cupPairing
-- name    : GroundTheory.ProfCoh.DualityHypotheses.fromSubgroupOf_cupPairing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:24.802483+00:00
-- url     : https://prove2.me/theorems/5d8edb43-173b-5b6a-9799-8ff7ffcf64b3
-- title:
--   Duality Hypotheses: from Subgroup Of cup Pairing
-- statement:
--   The Duality Hypotheses construction uses the from Subgroup Of cup Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L182-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L182-L195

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
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
omit [CompactSpace G]

theorem GroundTheory.ProfCoh.DualityHypotheses.fromSubgroupOf_cupPairing {U V : OpenSubgroup G} (hVU : V ≤ U) (hD : ∀ d : D, n • d = 0)
    (a : cohomology (zmodRep.{u} ((V : Subgroup G).subgroupOf U) n) 1)
    (b : cohomology (Rep.res ((V : Subgroup G).subgroupOf U).subtype
      (Rep.res (U : Subgroup G).subtype D)) 1) :
    fromSubgroupOf hVU D 2 (cupPairing (zmodMulPairing n (Rep.res ((V : Subgroup G).subgroupOf U).subtype
        (Rep.res (U : Subgroup G).subtype D)) hD) (show 1 + 1 = 2 from rfl) a b) =
      cupPairing (zmodMulPairing n (Rep.res (V : Subgroup G).subtype D) hD) (show 1 + 1 = 2 from rfl)
        (cohomologyMapAlong
          (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
          (continuous_subgroupOfEquivOfLe_symm _) (zmodSubgroupOfHom n hVU) 1 a)
        (fromSubgroupOf hVU D 1 b) := by sorry
