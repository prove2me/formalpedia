-- Prove2me | Theorems.hex_9d.hex_5a.Thm_GroundTheory_ProfCoh_cohomologyOneRootsEquiv_symm_mk
-- name    : GroundTheory.ProfCoh.cohomologyOneRootsEquiv_symm_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:04:28.889849+00:00
-- url     : https://prove2.me/theorems/9d5a7269-e291-53bd-b466-ff408f8c78df
-- title:
--   Prof Coh: cohomology One Roots Equiv symm mk
-- statement:
--   The Prof Coh construction uses the cohomology One Roots Equiv symm mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CohomologyKummer.lean#L289-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CohomologyKummer.lean#L289-L291

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Definitions.hex_ca.hex_9b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveDefs
import Definitions.hex_28.hex_0e.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyKummer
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
open CategoryTheory IntermediateField
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U) {l : ℕ} (hl : (l : K) ≠ 0)

theorem GroundTheory.ProfCoh.cohomologyOneRootsEquiv_symm_mk (u : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
    (cohomologyOneRootsEquiv h hl).symm (Submodule.Quotient.mk u) = kummerOpenHom h hl u := by sorry
