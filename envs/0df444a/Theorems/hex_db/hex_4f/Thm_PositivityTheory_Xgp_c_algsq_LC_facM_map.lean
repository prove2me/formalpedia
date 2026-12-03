-- Prove2me | Theorems.hex_db.hex_4f.Thm_PositivityTheory_Xgp_c_algsq_LC_facM_map
-- name    : PositivityTheory.Xgp.c_algsq.LC.facM_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:15.497195+00:00
-- url     : https://prove2.me/theorems/db4f73ea-4592-5eda-9f85-24f7f8af4c84
-- title:
--   LC: fac M map
-- statement:
--   The LC construction uses the fac M map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L22-L25

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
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

theorem PositivityTheory.Xgp.c_algsq.LC.facM_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (h : Matrix (Fin N) (Fin N) R) (i : Fin N) :
    facM j a (h.map f) i = f (facM j a h i) := by sorry
