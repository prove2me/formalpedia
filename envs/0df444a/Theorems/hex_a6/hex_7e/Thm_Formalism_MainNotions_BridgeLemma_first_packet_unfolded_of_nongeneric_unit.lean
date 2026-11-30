-- Prove2me | Theorems.hex_a6.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_first_packet_unfolded_of_nongeneric_unit
-- name    : Formalism.MainNotions.BridgeLemma.first_packet_unfolded_of_nongeneric_unit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:55.036349+00:00
-- url     : https://prove2.me/theorems/a67e681c-aa80-5ea9-9bbd-59d958f33356
-- title:
--   Bridge Lemma: first packet unfolded of nongeneric unit
-- statement:
--   The Bridge Lemma construction uses the first packet unfolded of nongeneric unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L612-L614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L612-L614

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

theorem Formalism.MainNotions.BridgeLemma.first_packet_unfolded_of_nongeneric_unit (a : UniformConstantsAndStatements.AdmC) {c C : ℝ} (hc : c < a.cL) (hN : NGOneF Fm g C) :
    UniformConstantsAndStatements.FirstFiltrationHypotheses Fm g a → UniformConstantsAndStatements.ConclusionF1 Fm g c (C + 1) := by sorry
