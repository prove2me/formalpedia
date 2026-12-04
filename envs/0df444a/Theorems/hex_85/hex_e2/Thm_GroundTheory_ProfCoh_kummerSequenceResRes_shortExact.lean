-- Prove2me | Theorems.hex_85.hex_e2.Thm_GroundTheory_ProfCoh_kummerSequenceResRes_shortExact
-- name    : GroundTheory.ProfCoh.kummerSequenceResRes_shortExact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:39:02.242391+00:00
-- url     : https://prove2.me/theorems/85e243a3-4ae7-5ca6-89ee-de1f2fe6efb7
-- title:
--   Prof Coh: kummer Sequence Res Res short Exact
-- statement:
--   The Prof Coh construction uses the kummer Sequence Res Res short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/SubsingletonCohomologyOneGalUnitsSubgroupOf.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/SubsingletonCohomologyOneGalUnitsSubgroupOf.lean#L82-L84

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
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
open CategoryTheory
universe u
variable {K Ksep : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {l : ℕ}
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.ProfCoh.kummerSequenceResRes_shortExact (hl : (l : K) ≠ 0) (U : Subgroup Gal(Ksep/K)) (N : Subgroup U) :
    (kummerSequenceResRes (K := K) (Ksep := Ksep) l U N).ShortExact := by sorry
