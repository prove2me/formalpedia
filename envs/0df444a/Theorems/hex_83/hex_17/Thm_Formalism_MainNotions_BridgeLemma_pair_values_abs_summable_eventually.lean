-- Prove2me | Theorems.hex_83.hex_17.Thm_Formalism_MainNotions_BridgeLemma_pair_values_abs_summable_eventually
-- name    : Formalism.MainNotions.BridgeLemma.pair_values_abs_summable_eventually
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:12:03.071455+00:00
-- url     : https://prove2.me/theorems/83172e30-9959-5897-a2d4-5b1a0e2bd21e
-- title:
--   Bridge Lemma: pair values abs summable eventually
-- statement:
--   The Bridge Lemma construction uses the pair values abs summable eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L631-L633
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L631-L633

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

theorem Formalism.MainNotions.BridgeLemma.pair_values_abs_summable_eventually (hP : PX.PairAbsF Fm) :
    OwnEv Fm fun C' Cl x i => UniformConstantsAndStatements.Hyp (Fm.D x i) (Fm.L x i) (g.wth C' Cl) → PX.PairAbs (Fm.D x i) := by sorry
