-- Prove2me | Theorems.hex_61.hex_e3.Thm_GroundTheory_ProfCoh_isLocallyConstant_charAdd
-- name    : GroundTheory.ProfCoh.isLocallyConstant_charAdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:11.384196+00:00
-- url     : https://prove2.me/theorems/61e3a458-30b2-5bbe-a8b6-2d000bb8d0d8
-- title:
--   Prof Coh: is Locally Constant char Add
-- statement:
--   The Prof Coh construction uses the is Locally Constant char Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupProf.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupProf.lean#L26-L32

import Mathlib
import Definitions.hex_07.hex_7f.Def_GroundTheory_ProfiniteCohomology_CyclicCupGaloisDefs
import Definitions.hex_8a.hex_f9.Def_GroundTheory_ProfiniteCohomology_CyclicCupInflation
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.isLocallyConstant_charAdd (χ : Additive G →ₜ+ QZ) :
    IsLocallyConstant fun g : G => charAdd χ (Additive.ofMul g) := by sorry
