-- Prove2me | Theorems.hex_b1.hex_e8.Thm_PositivityTheory_Xgp_c_fm_exists_flags_chgbasis_Mn_lowerUni
-- name    : PositivityTheory.Xgp.c_fm_exists_flags_chgbasis.Mn.lowerUni
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:47.304573+00:00
-- url     : https://prove2.me/theorems/b1e8af8c-5583-4a22-aeb1-c46536dbd9c1
-- title:
--   Mn: lower Uni
-- statement:
--   The Mn construction uses the lower Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsChgbasis.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsChgbasis.lean#L26-L28

import Mathlib
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a0.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AdjoinLow
import Definitions.hex_0f.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsChgbasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_chgbasis
variable {N : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem PositivityTheory.Xgp.c_fm_exists_flags_chgbasis.Mn.lowerUni [Nontrivial R] {M : Matrix (Fin N) (Fin N) R} (h : IsLowerUni M) : Mn M := by sorry
