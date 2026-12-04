-- Prove2me | Theorems.hex_66.hex_b0.Thm_Formalism_L2_G_Cmp_locWBack_proved
-- name    : Formalism.L2.G.Cmp.locWBack_proved
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:41.600512+00:00
-- url     : https://prove2.me/theorems/66b001e4-29be-517f-9dd6-7c257edc2ee7
-- title:
--   Cmp: loc WBack proved
-- statement:
--   The Cmp construction uses the loc WBack proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ExistsPrimeToLe.lean#L55-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ExistsPrimeToLe.lean#L55-L106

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
variable {D : D7}

theorem Formalism.L2.G.Cmp.locWBack_proved (T : ∀ u : D.what₂.Word, Forms0 D u) : LocWBack T := by sorry
