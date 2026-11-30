-- Prove2me | Theorems.hex_89.hex_03.Thm_Formalism_MainNotions_BridgeLemma_NGOneAt_of_pairAbs
-- name    : Formalism.MainNotions.BridgeLemma.NGOneAt_of_pairAbs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:53:18.26913+00:00
-- url     : https://prove2.me/theorems/8903b062-435d-5222-9f52-00cc8ab8f4b4
-- title:
--   Bridge Lemma: NGOne At of pair Abs
-- statement:
--   The Bridge Lemma construction uses the NGOne At of pair Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L192-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L192-L198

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

theorem Formalism.MainNotions.BridgeLemma.NGOneAt_of_pairAbs (large₂ : SizeData₂ D) {u u' : D.what₂.Word} {C : ℝ}
    (hS : Summable (fun p : D.s.Pair u u' => ‖D.s.pval p‖))
    (hb : gaG D * (∑' p : ngOne D u u', D.s.pval p.1).re ≤
      (2 : ℝ) ^ (-((D.R.k : ℝ) - 2 * (D.R.rS : ℝ) - 5)) *
        Real.exp (C * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
        ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar) : NGOneAt D large₂ u u' C := by sorry
