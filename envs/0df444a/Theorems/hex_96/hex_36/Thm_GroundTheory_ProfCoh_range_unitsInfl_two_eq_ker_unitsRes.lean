-- Prove2me | Theorems.hex_96.hex_36.Thm_GroundTheory_ProfCoh_range_unitsInfl_two_eq_ker_unitsRes
-- name    : GroundTheory.ProfCoh.range_unitsInfl_two_eq_ker_unitsRes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:36.696168+00:00
-- url     : https://prove2.me/theorems/9636fab4-971f-5411-9f32-44908c692079
-- title:
--   Prof Coh: range units Infl two eq ker units Res
-- statement:
--   The Prof Coh construction uses the range units Infl two eq ker units Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderInfRes.lean#L200-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderInfRes.lean#L200-L210

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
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
open CategoryTheory CategoryTheory.Limits
universe u
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
variable [Normal K F]
variable [FiniteDimensional K M] [IsGalois K M]

theorem GroundTheory.ProfCoh.range_unitsInfl_two_eq_ker_unitsRes :
    LinearMap.range (unitsInfl K F M 2).hom = LinearMap.ker (unitsRes K F M 2).hom := by sorry
