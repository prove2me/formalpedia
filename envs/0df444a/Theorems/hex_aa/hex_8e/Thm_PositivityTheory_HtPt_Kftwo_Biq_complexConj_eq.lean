-- Prove2me | Theorems.hex_aa.hex_8e.Thm_PositivityTheory_HtPt_Kftwo_Biq_complexConj_eq
-- name    : PositivityTheory.HtPt.Kftwo.Biq.complexConj_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:07:13.875995+00:00
-- url     : https://prove2.me/theorems/aa8e3a64-b3fc-5106-b799-666f891074aa
-- title:
--   Biq: complex Conj eq
-- statement:
--   The Biq construction uses the complex Conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHost.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHost.lean#L63-L66

import Mathlib
import Definitions.hex_0b.hex_9b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoDefs
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_59.hex_55.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [NumberField F] {m : ℕ} (B : Biq F m)
variable [IsCMField F]

theorem PositivityTheory.HtPt.Kftwo.Biq.complexConj_eq (hm : 0 < m) (x : F) : IsCMField.complexConj F x = B.σ (B.τ x) := by sorry
