-- Prove2me | Theorems.hex_c5.hex_be.Thm_GroundTheory_ProfCoh_coindUnit_comp_coindEvalOne
-- name    : GroundTheory.ProfCoh.coindUnit_comp_coindEvalOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:36.614341+00:00
-- url     : https://prove2.me/theorems/c5be1c10-4be9-5132-9ef0-64385e094b29
-- title:
--   Prof Coh: coind Unit comp coind Eval One
-- statement:
--   The Prof Coh construction uses the coind Unit comp coind Eval One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L41-L46

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_25.hex_f6.Def_GroundTheory_ProfiniteCohomology_CoinducedModules
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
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
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (U : Subgroup G)

theorem GroundTheory.ProfCoh.coindUnit_comp_coindEvalOne (A : Rep.{u} k G) :
    (Rep.resFunctor U.subtype).map (coindUnit U A) ≫ coindEvalOne U (Rep.res U.subtype A) =
      𝟙 _ := by sorry
