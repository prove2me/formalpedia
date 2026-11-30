-- Prove2me | Theorems.hex_ce.hex_64.Thm_P2M_GroundTheory_ProfCoh_homology__zero_injective_498f39fa8891
-- name    : P2M_GroundTheory_ProfCoh_homology__zero_injective_498f39fa8891
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:09.591802+00:00
-- url     : https://prove2.me/theorems/ce641040-0244-550b-b9d8-08d4c9ddf66f
-- title:
--   P2 M Ground Theory Prof Coh homology  zero injective 498f39fa8891: P2 M Ground Theory Prof Coh homology  zero injective 498f39fa8891
-- statement:
--   The P2 M Ground Theory Prof Coh homology  zero injective 498f39fa8891 construction uses the P2 M Ground Theory Prof Coh homology  zero injective 498f39fa8891 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Higher.lean#L18-L26

import Mathlib
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_7f.hex_41.Def_GroundTheory_ProfiniteCohomology_CoinducedModules_CohomologyCoindCokernelIsoHom
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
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
open CategoryTheory Limits
universe u
variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{u} R) ℕ)

theorem P2M_GroundTheory_ProfCoh_homology__zero_injective_498f39fa8891 : Function.Injective (K.homologyπ 0).hom := by sorry

alias «GroundTheory».«ProfCoh».«homologyπ_zero_injective» := P2M_GroundTheory_ProfCoh_homology__zero_injective_498f39fa8891
