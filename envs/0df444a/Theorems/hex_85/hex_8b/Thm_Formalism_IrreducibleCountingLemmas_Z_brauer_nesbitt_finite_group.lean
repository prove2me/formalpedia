-- Prove2me | Theorems.hex_85.hex_8b.Thm_Formalism_IrreducibleCountingLemmas_Z_brauer_nesbitt_finite_group
-- name    : Formalism.IrreducibleCountingLemmas.Z.brauer_nesbitt_finite_group
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:44:00.054853+00:00
-- url     : https://prove2.me/theorems/858bd55a-6731-57c1-bcdb-a59d48ebaab7
-- title:
--   Z: brauer nesbitt finite group
-- statement:
--   The Z construction uses the brauer nesbitt finite group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/CardLtAddCardGtAddCardEq.lean#L707-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/CardLtAddCardGtAddCardEq.lean#L707-L708

import Definitions.hex_30.hex_f6.Def_Formalism_PadicSubsetSums_CentralIdempotents_FactorOverLocalSubalgebraMonic
import Definitions.hex_e0.hex_65.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZReuse
import Definitions.hex_da.hex_0b.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZCircleCharExtends
import Definitions.hex_d2.hex_04.Def_Formalism_PadicSubsetSums_StableGradedCounts_FactorOverLocalSubalgebra
import Definitions.hex_3a.hex_b8.Def_Formalism_PadicSubsetSums_StableGradedCounts_CharpolyFactorAnnihilator
import Definitions.hex_0d.hex_95.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZGoodCuspidal
import Definitions.hex_ae.hex_e9.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbitt
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.Z

theorem Formalism.IrreducibleCountingLemmas.Z.brauer_nesbitt_finite_group : BrauerNesbittFinite := by sorry
