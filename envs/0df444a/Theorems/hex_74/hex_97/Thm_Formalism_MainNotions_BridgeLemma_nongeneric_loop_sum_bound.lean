-- Prove2me | Theorems.hex_74.hex_97.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_loop_sum_bound
-- name    : Formalism.MainNotions.BridgeLemma.nongeneric_loop_sum_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:46.322803+00:00
-- url     : https://prove2.me/theorems/7497553b-19c9-4eaf-b064-84287244bd1d
-- title:
--   Bridge Lemma: nongeneric loop sum bound
-- statement:
--   The Bridge Lemma construction uses the nongeneric loop sum bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L82-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L82-L105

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

theorem Formalism.MainNotions.BridgeLemma.nongeneric_loop_sum_bound (h0 : SplitsE D (D.host.g 0)) (h1 : SplitsE D (D.host.g 1)) {u u' : D.what₂.Word} {c : ℝ}
    (hB : UnitaryVolumeMass.LoopPairSumBound D u u' c) :
    Summable (fun p : ngLoop D u u' => ‖D.s.pval p.1‖) ∧
    gaG D * ∑' p : ngLoop D u u', ‖D.s.pval p.1‖ ≤
      Real.exp (-(c * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) *
        ((D.duS u : ℝ) * (D.duS u' : ℝ)) / D.what₂.Dstar := by sorry
