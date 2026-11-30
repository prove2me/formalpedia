-- Prove2me | Theorems.hex_84.hex_c5.Thm_PositivityTheory_Xgp_c_bm_exists_period_dM_mul
-- name    : PositivityTheory.Xgp.c_bm_exists_period.dM_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:29.909732+00:00
-- url     : https://prove2.me/theorems/84c54bcd-aa32-5d22-923a-e658962b8f31
-- title:
--   c bm exists period: d M mul
-- statement:
--   The c bm exists period construction uses the d M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenDet.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenDet.lean#L62-L75

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_6c.hex_f7.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem PositivityTheory.Xgp.c_bm_exists_period.dM_mul {s : Set X} {A : X → Matrix I J ℂ} {B : X → Matrix J K ℂ} (hA : HolM s A) (hB : HolM s B) {u : X}
    (hu : s ∈ nhds u) (v : X) : dM (fun x => A x * B x) u v = dM A u v * B u + A u * dM B u v := by sorry
