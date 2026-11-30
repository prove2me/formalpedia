-- Prove2me | Theorems.hex_d6.hex_69.Thm_GlobalTheory_exists_integral_unit_matrix_gauge
-- name    : GlobalTheory.exists_integral_unit_matrix_gauge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:48:20.608204+00:00
-- url     : https://prove2.me/theorems/d669c445-78c3-4eb8-8780-f59311d0af6d
-- title:
--   Global Theory: exists integral unit matrix gauge
-- statement:
--   The Global Theory construction uses the exists integral unit matrix gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnitMatrixGauge.lean#L309-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnitMatrixGauge.lean#L309-L319

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.QuadDeriv
open GlobalTheory
open MatrixGauge

theorem GlobalTheory.exists_integral_unit_matrix_gauge :
    ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k] (B : FB R d O) (h : PS k 2 d), B.IsCanonGauge k h → ∀ (w0 : O) (m n : ℕ) (x : Fin m → Fin n → O), ∃ U : PS R m d, constantCoeff U = 1 ∧ FB.toK k U = FB.expS k ((∑ j : Fin n, ev (n := m) ![(List.finRange m).foldr (fun b acc => addOf (B.FK k) (comp1 (B.actK k (x b j)) (pt k d b)) acc) 0] (B.hL k h w0)) - ∑ b : Fin m, ∑ b' : Fin m, ev (n := m) ![pt k d b, comp1 (B.actK k (w0 * ∑ j : Fin n, star (x b j) * x b' j)) (pt k d b')] h) := by sorry
