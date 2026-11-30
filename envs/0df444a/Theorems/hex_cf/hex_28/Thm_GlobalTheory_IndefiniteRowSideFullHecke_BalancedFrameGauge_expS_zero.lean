-- Prove2me | Theorems.hex_cf.hex_28.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedFrameGauge_expS_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge.expS_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:54.841797+00:00
-- url     : https://prove2.me/theorems/cf2887f8-cb32-5492-bd47-eec0120e722d
-- title:
--   Balanced Frame Gauge: exp S zero
-- statement:
--   The Balanced Frame Gauge construction uses the exp S zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BalancedFrameGauge.lean#L142-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BalancedFrameGauge.lean#L142-L147

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge
variable {k : Type} [CommRing k] {g m n : ℕ} {O : Type} [CommRing O]

theorem GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge.expS_zero [Algebra ℚ k] : FB.expS k (0 : PS k n g) = 1 := by sorry
