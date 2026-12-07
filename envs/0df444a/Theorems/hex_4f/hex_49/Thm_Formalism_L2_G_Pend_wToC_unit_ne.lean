-- Prove2me | Theorems.hex_4f.hex_49.Thm_Formalism_L2_G_Pend_wToC_unit_ne
-- name    : Formalism.L2.G.Pend.wToC_unit_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T20:45:51.165478+00:00
-- url     : https://prove2.me/theorems/4f499eb1-e45f-57b4-959a-b8edc9c43be0
-- title:
--   Pend: w To C unit ne
-- statement:
--   The Pend construction uses the w To C unit ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L79-L79

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p : ℕ} [Fact p.Prime] (g : G1 p)
variable {g}

theorem Formalism.L2.G.Pend.wToC_unit_ne (u : (WW p)ˣ) : wToC p (u : WW p) ≠ 0 := by sorry
