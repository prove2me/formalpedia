-- Prove2me | Theorems.hex_81.hex_90.Thm_Formalism_MainNotions_BridgeLemma_second_packet_bound_of_summable
-- name    : Formalism.MainNotions.BridgeLemma.second_packet_bound_of_summable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:04:07.139598+00:00
-- url     : https://prove2.me/theorems/8190c315-a7f8-47ba-9fa3-b327f7cbd3ff
-- title:
--   Bridge Lemma: second packet bound of summable
-- statement:
--   The Bridge Lemma construction uses the second packet bound of summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L200-L205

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
variable (D : D7)

theorem Formalism.MainNotions.BridgeLemma.second_packet_bound_of_summable (large₂ : SizeData₂ D) {C : ℝ}
    (hS : ∀ u : D.what₂.Word, Summable (fun p : D.s.Pair u u => ‖D.s.pval p‖))
    (hb : ∀ u : D.what₂.Word, ‖(gaG D : ℂ) * ∑' p : UnitaryVolumeMass.scalG D u u, D.s.pval p.1‖ ≤
      Real.exp (C * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * (D.duS u : ℝ) ^ 2 / D.what₂.Dstar) :
    UnitaryVolumeMass.GenericScalarPairSum D large₂ C := by sorry
