-- Prove2me | Theorems.hex_7d.hex_f2.Thm_PositivityTheory_ThKR_LL_isUnit_ph
-- name    : PositivityTheory.ThKR.LL.isUnit_ph
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:59:17.945445+00:00
-- url     : https://prove2.me/theorems/7df29bf1-26df-46a8-a5cd-bd58849a42c1
-- title:
--   LL: is Unit ph
-- statement:
--   The LL construction uses the is Unit ph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/IsoOfIntegral.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/IsoOfIntegral.lean#L73-L74

import Definitions.hex_98.hex_54.Def_Development_WeilBound_ThetaLifts_Reductions_HasDerivAtSchwartzToL2
import Definitions.hex_d5.hex_94.Def_Development_WeilBound_ThetaLifts_Reductions_IsoOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology
open scoped Real RealInnerProductSpace FourierTransform
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.LL
variable {l : Type} [Fintype l]

theorem PositivityTheory.ThKR.LL.isUnit_ph (S : Eu l →L[ℝ] Eu l) : IsUnit (ph S) := by sorry
