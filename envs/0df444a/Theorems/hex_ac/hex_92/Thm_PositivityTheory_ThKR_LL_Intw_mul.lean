-- Prove2me | Theorems.hex_ac.hex_92.Thm_PositivityTheory_ThKR_LL_Intw_mul
-- name    : PositivityTheory.ThKR.LL.Intw.mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:41:34.388988+00:00
-- url     : https://prove2.me/theorems/ac92c04f-2db2-49a6-8a39-92f94adc7235
-- title:
--   Intw: mul
-- statement:
--   The Intw construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/IsoOfIntegral.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/IsoOfIntegral.lean#L24-L25

import Definitions.hex_98.hex_54.Def_Development_WeilBound_ThetaLifts_Reductions_HasDerivAtSchwartzToL2
import Definitions.hex_d5.hex_94.Def_Development_WeilBound_ThetaLifts_Reductions_IsoOfIntegral
import Theorems.hex_68.hex_c3.Thm_PositivityTheory_ThKR_LL_LD_mul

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

theorem PositivityTheory.ThKR.LL.Intw.mul {S T : Sch l →L[ℂ] Sch l} {p q p' q' p'' q'' : Eu l} (hS : Intw S p' q' p'' q'') (hT : Intw T p q p' q') :
    Intw (S * T) p q p'' q'' := by sorry
