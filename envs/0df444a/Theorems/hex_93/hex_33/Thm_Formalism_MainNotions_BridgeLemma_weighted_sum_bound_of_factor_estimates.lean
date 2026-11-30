-- Prove2me | Theorems.hex_93.hex_33.Thm_Formalism_MainNotions_BridgeLemma_weighted_sum_bound_of_factor_estimates
-- name    : Formalism.MainNotions.BridgeLemma.weighted_sum_bound_of_factor_estimates
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:11:55.59992+00:00
-- url     : https://prove2.me/theorems/9333b9e9-fb9c-4f32-982a-016eaafa7bb7
-- title:
--   Bridge Lemma: weighted sum bound of factor estimates
-- statement:
--   The Bridge Lemma construction uses the weighted sum bound of factor estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L324-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L324-L357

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
open scoped ENNReal
variable (D : D7)
variable {D} {u u' : D.what₂.Word}

theorem Formalism.MainNotions.BridgeLemma.weighted_sum_bound_of_factor_estimates (O : NGObj D u u') {S G1 cc p B2 B3 B4 : ℝ} {MM : ℝ≥0∞}
    (hG1 : 0 ≤ G1) (hcc : 0 ≤ cc) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4) (hg : 0 ≤ gaG D)
    (h1 : StepClass O S) (h24 : StepMean O G1 cc p) (hB : StepB O p B2 MM)
    (h7b : ∑' γ : PtB D u u', ENNReal.ofReal (ThB.wPt D γ.1)⁻¹ ≤ ENNReal.ofReal B3)
    (hM : ENNReal.ofReal (gaG D * cc) * MM ≤ ENNReal.ofReal B4) :
    gaG D * S ≤ G1 * B2 * B3 * B4 := by sorry
