-- Prove2me | Theorems.hex_54.hex_05.Thm_GroundTheory_ProfCoh_unramifiedLevel_eq
-- name    : GroundTheory.ProfCoh.unramifiedLevel_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:13:10.340022+00:00
-- url     : https://prove2.me/theorems/5405a079-deae-5896-8cc5-4b15a2c8ab5c
-- title:
--   Prof Coh: unramified Level eq
-- statement:
--   The Prof Coh construction uses the unramified Level eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantDefs.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantDefs.lean#L29-L30

import Mathlib
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]

theorem GroundTheory.ProfCoh.unramifiedLevel_eq (n : ℕ+) : unramifiedLevel F Ω n = F⟮unramifiedRoot F Ω n⟯ := by sorry
