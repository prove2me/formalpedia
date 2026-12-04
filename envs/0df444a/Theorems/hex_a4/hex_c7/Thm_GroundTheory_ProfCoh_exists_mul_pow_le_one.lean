-- Prove2me | Theorems.hex_a4.hex_c7.Thm_GroundTheory_ProfCoh_exists_mul_pow_le_one
-- name    : GroundTheory.ProfCoh.exists_mul_pow_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:11.054546+00:00
-- url     : https://prove2.me/theorems/a4c748ac-931f-566c-9fb5-5ef3c688c672
-- title:
--   Prof Coh: exists mul pow le one
-- statement:
--   The Prof Coh construction uses the exists mul pow le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/SUnits.lean#L25-L36

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u

theorem GroundTheory.ProfCoh.exists_mul_pow_le_one {a b : WithZero (Multiplicative ℤ)} (ha0 : a ≠ 0) (ha : a < 1)
    (hb : b ≠ 0) : ∃ N : ℕ, b * a ^ N ≤ 1 := by sorry
