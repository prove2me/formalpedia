-- Prove2me | Theorems.hex_68.hex_33.Thm_PositivityTheory_Xgp_c_algsq_LC_detFac_map
-- name    : PositivityTheory.Xgp.c_algsq.LC.detFac_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:17.178658+00:00
-- url     : https://prove2.me/theorems/6833beb5-71ef-5d60-a62b-9220c00a15ee
-- title:
--   LC: det Fac map
-- statement:
--   The LC construction uses the det Fac map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L27-L30

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
import Theorems.hex_1a.hex_6a.Thm_PositivityTheory_Xgp_W_detFac_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_algsq PositivityTheory.Xgp.c_algsq.LC
open GlobalTheory.CompanionTheory.Ar.PB.CPts
variable {N j : ℕ} {a b ca cb : Fin N} {L : Type} [Field L]

theorem PositivityTheory.Xgp.c_algsq.LC.detFac_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (h : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    detFac j i (h.map f) = f (detFac j i h) := by sorry
