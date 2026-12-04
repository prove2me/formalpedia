-- Prove2me | Theorems.hex_68.hex_d8.Thm_Formalism_L2_G_Cmp_exists_prime_to_le
-- name    : Formalism.L2.G.Cmp.exists_prime_to_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:20:08.809184+00:00
-- url     : https://prove2.me/theorems/68d855ef-b327-5862-b2fb-019b311167ca
-- title:
--   Cmp: exists prime to le
-- statement:
--   The Cmp construction uses the exists prime to le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ExistsPrimeToLe.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ExistsPrimeToLe.lean#L15-L45

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Definitions.hex_ff.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDenominatorThird
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain WithZero
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem Formalism.L2.G.Cmp.exists_prime_to_le (P : HeightOneSpectrum R) (d : R) (hd : d ≠ 0) :
    ∃ s : R, s ∉ P.asIdeal ∧ ∀ v : HeightOneSpectrum R, v ≠ P → v.intValuation s ≤ v.intValuation d := by sorry
