-- Prove2me | Theorems.hex_a5.hex_f2.Thm_GroundTheory_ProfCoh_eq_unramifiedLevel_of_isUnramifiedSubextension
-- name    : GroundTheory.ProfCoh.eq_unramifiedLevel_of_isUnramifiedSubextension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:16:56.223504+00:00
-- url     : https://prove2.me/theorems/a5f229fc-4da6-55e2-a6b0-6285119441a7
-- title:
--   Prof Coh: eq unramified Level of is Unramified Subextension
-- statement:
--   The Prof Coh construction uses the eq unramified Level of is Unramified Subextension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantDefs.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantDefs.lean#L46-L49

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

theorem GroundTheory.ProfCoh.eq_unramifiedLevel_of_isUnramifiedSubextension {E : IntermediateField F Ω}
    (hE : IsUnramifiedSubextension E) {n : ℕ+} (hn : Module.finrank F E = n) :
    E = unramifiedLevel F Ω n := by sorry
