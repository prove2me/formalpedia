-- Prove2me | Theorems.hex_72.hex_3e.Thm_GroundTheory_ProfCoh_isUnramifiedIn_of_le
-- name    : GroundTheory.ProfCoh.isUnramifiedIn_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:50:45.630549+00:00
-- url     : https://prove2.me/theorems/723eb674-e2a4-41ed-a7c3-098b1163b0cd
-- title:
--   Prof Coh: is Unramified In of le
-- statement:
--   The Prof Coh construction uses the is Unramified In of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/Unramified.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/Unramified.lean#L21-L35

import Mathlib
import Definitions.hex_30.hex_92.Def_GroundTheory_ProfiniteCohomology_GaloisModules_FixedField
import Definitions.hex_fd.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_MaxUnramifiedOutside
import Definitions.hex_c1.hex_1f.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Ramification
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain
open scoped Pointwise
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

theorem GroundTheory.ProfCoh.isUnramifiedIn_of_le {E M : IntermediateField F Ω} (h : E ≤ M) [FiniteDimensional F M]
    (v : HeightOneSpectrum (𝓞 F)) (hM : Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by sorry
