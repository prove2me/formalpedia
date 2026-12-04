-- Prove2me | Theorems.hex_7a.hex_57.Thm_GroundTheory_ProfCoh_galCupClass_eq_zero_iff
-- name    : GroundTheory.ProfCoh.galCupClass_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:07:12.195257+00:00
-- url     : https://prove2.me/theorems/7a57e465-a32d-5c6c-8d5b-eb89a5a16ccc
-- title:
--   Prof Coh: gal Cup Class eq zero iff
-- statement:
--   The Prof Coh construction uses the gal Cup Class eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L160-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CyclicCupBrauer.lean#L160-L197

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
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
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.galCupClass_eq_zero_iff (χ : Additive Gal(L/K) →ₜ+ QZ) (a : Kˣ) :
    galCupClass K L χ a = 0 ↔ ∃ y : fixedField (charKer (charAdd χ)), Algebra.norm K y = (a : K) := by sorry
