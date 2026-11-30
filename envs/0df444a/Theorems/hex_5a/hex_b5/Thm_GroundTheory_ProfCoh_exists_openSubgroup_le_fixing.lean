-- Prove2me | Theorems.hex_5a.hex_b5.Thm_GroundTheory_ProfCoh_exists_openSubgroup_le_fixing
-- name    : GroundTheory.ProfCoh.exists_openSubgroup_le_fixing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:07:49.987288+00:00
-- url     : https://prove2.me/theorems/5ab53a75-20a9-523e-851f-87c5b9ee0845
-- title:
--   Prof Coh: exists open Subgroup le fixing
-- statement:
--   The Prof Coh construction uses the exists open Subgroup le fixing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L99-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/Devissage.lean#L99-L121

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_a7.hex_8a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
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
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.exists_openSubgroup_le_fixing (U W₀ : OpenSubgroup G) (M : Rep.{u} k (U : Subgroup G))
    [IsDiscreteRep M] [Finite M] :
    ∃ (V : OpenSubgroup G) (_ : (V : Subgroup G) ≤ U), V ≤ W₀ ∧
      ∀ (g : (V : Subgroup G).subgroupOf U) (m : M), M.ρ g m = m := by sorry
