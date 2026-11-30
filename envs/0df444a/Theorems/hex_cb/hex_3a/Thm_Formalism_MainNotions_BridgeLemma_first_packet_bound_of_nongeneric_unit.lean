-- Prove2me | Theorems.hex_cb.hex_3a.Thm_Formalism_MainNotions_BridgeLemma_first_packet_bound_of_nongeneric_unit
-- name    : Formalism.MainNotions.BridgeLemma.first_packet_bound_of_nongeneric_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:10:39.996159+00:00
-- url     : https://prove2.me/theorems/cb3af48f-b961-592b-b540-5d3f70dbb487
-- title:
--   Bridge Lemma: first packet bound of nongeneric unit
-- statement:
--   The Bridge Lemma construction uses the first packet bound of nongeneric unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L567-L610
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L567-L610

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps) (g : UniformConstantsAndStatements.Given)

theorem Formalism.MainNotions.BridgeLemma.first_packet_bound_of_nongeneric_unit {cL c C : ℝ} (hc : c < cL) (h4 : UniformConstantsAndStatements.admF4 Fm g) (h9 : UniformConstantsAndStatements.admF9 Fm g cL)
    (hN : NGOneF Fm g C) : UniformConstantsAndStatements.ConclusionF1 Fm g c (C + 1) := by sorry
