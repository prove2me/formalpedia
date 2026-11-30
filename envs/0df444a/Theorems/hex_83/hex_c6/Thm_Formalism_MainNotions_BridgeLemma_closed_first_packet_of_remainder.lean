-- Prove2me | Theorems.hex_83.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_closed_first_packet_of_remainder
-- name    : Formalism.MainNotions.BridgeLemma.closed_first_packet_of_remainder
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:51.590044+00:00
-- url     : https://prove2.me/theorems/83c6fe97-a814-5181-a27f-a4678d9ee5cc
-- title:
--   Bridge Lemma: closed first packet of remainder
-- statement:
--   The Bridge Lemma construction uses the closed first packet of remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L667-L676
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L667-L676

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

theorem Formalism.MainNotions.BridgeLemma.closed_first_packet_of_remainder (𝒞 : FamClass)
    (h : ∀ (g : UniformConstantsAndStatements.Given) (CNG secondBesselConstant CM Ce cL : ℝ), 0 < cL → ∃ Aw Ch : ℝ, ∀ Cg Cb Cgw Cbw : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      Closed 𝒞 fun Fm _ => FirstPacketRemainder Fm g ⟨CNG, Ch, Cg, Cb, secondBesselConstant, Aw, Cgw, Cbw, CM, Ce, 0, cL⟩ C) :
    UniformConstantsAndStatements.UniformClosedFormStatement 𝒞 := by sorry
