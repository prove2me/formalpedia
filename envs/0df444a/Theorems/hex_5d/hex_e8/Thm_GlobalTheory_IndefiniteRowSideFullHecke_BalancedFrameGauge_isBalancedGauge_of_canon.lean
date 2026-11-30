-- Prove2me | Theorems.hex_5d.hex_e8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedFrameGauge_isBalancedGauge_of_canon
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge.isBalancedGauge_of_canon
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:59:59.741141+00:00
-- url     : https://prove2.me/theorems/5de86541-de17-41db-a9d3-88f83dafd2a5
-- title:
--   Balanced Frame Gauge: is Balanced Gauge of canon
-- statement:
--   The Balanced Frame Gauge construction uses the is Balanced Gauge of canon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BalancedFrameGauge.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/BalancedFrameGauge.lean#L29-L31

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
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge.isBalancedGauge_of_canon (B : FB R d O) (h : PS k 2 d) (hh : B.IsCanonGauge k h) :
    IsBalancedGauge k B h := by sorry
