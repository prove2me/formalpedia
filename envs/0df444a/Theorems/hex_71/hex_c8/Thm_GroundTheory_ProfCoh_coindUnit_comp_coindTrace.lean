-- Prove2me | Theorems.hex_71.hex_c8.Thm_GroundTheory_ProfCoh_coindUnit_comp_coindTrace
-- name    : GroundTheory.ProfCoh.coindUnit_comp_coindTrace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:37.458054+00:00
-- url     : https://prove2.me/theorems/71c8d984-c3e1-5462-bc85-37d7531301e2
-- title:
--   Prof Coh: coind Unit comp coind Trace
-- statement:
--   The Prof Coh construction uses the coind Unit comp coind Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L94-L105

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
variable (A : Rep.{u} k G)
variable [U.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

theorem GroundTheory.ProfCoh.coindUnit_comp_coindTrace : coindUnit U A ≫ coindTrace U A = U.index • 𝟙 A := by sorry
