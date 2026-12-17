-- Prove2me | Theorems.hex_b2.hex_db.Thm_AnalyticReference_An_sum_Iic_tele
-- name    : AnalyticReference.An.sum_Iic_tele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:23:48.082606+00:00
-- url     : https://prove2.me/theorems/b2db3bc2-54cf-5128-9b69-3dcbb662d251
-- title:
--   An: sum Iic tele
-- statement:
--   The An construction uses the sum Iic tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ReferenceGeometryHolomorphicInverse.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ReferenceGeometryHolomorphicInverse.lean#L14-L22

import Definitions.hex_7a.hex_f3.Def_Development_WeilBound_CoreStatements_CentralCharts_IsCoeffAtOfSmul
import Definitions.hex_8d.hex_c9.Def_Development_WeilBound_CoreStatements_CentralCharts_ChartAnalytic
import Definitions.hex_38.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_OneLeDimFl
import Definitions.hex_92.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdegStatement
import Definitions.hex_08.hex_74.Def_Development_WeilBound_CoreStatements_CentralCharts_ReferenceGeometryHolomorphicInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology

theorem AnalyticReference.An.sum_Iic_tele {N : ℕ} (g : ℕ → ℝ) (i : Fin N) :
    ∑ k ∈ Finset.Iic i, (g ((k : ℕ) + 1) - g k) = g ((i : ℕ) + 1) - g 0 := by sorry
