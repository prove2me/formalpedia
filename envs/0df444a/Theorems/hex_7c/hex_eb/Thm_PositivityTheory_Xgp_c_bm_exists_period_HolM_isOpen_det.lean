-- Prove2me | Theorems.hex_7c.hex_eb.Thm_PositivityTheory_Xgp_c_bm_exists_period_HolM_isOpen_det
-- name    : PositivityTheory.Xgp.c_bm_exists_period.HolM.isOpen_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:07:15.56868+00:00
-- url     : https://prove2.me/theorems/7cebc2c6-5b71-5577-817b-75e9195c3ea1
-- title:
--   Hol M: is Open det
-- statement:
--   The Hol M construction uses the is Open det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenDet.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenDet.lean#L55-L57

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

theorem PositivityTheory.Xgp.c_bm_exists_period.HolM.isOpen_det [DecidableEq I] {s : Set X} {A : X → Matrix I I ℂ} (hA : HolM s A) (hs : IsOpen s) :
    IsOpen {x ∈ s | (A x).det ≠ 0} := by sorry
