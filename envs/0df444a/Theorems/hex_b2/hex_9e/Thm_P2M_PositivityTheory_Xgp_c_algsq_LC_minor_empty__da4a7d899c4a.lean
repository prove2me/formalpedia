-- Prove2me | Theorems.hex_b2.hex_9e.Thm_P2M_PositivityTheory_Xgp_c_algsq_LC_minor_empty__da4a7d899c4a
-- name    : P2M_PositivityTheory_Xgp_c_algsq_LC_minor_empty__da4a7d899c4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:06.203692+00:00
-- url     : https://prove2.me/theorems/b29edcf4-e1fc-56ce-8036-4a836f2382f8
-- title:
--   P2 M Positivity Theory Xgp c algsq LC minor empty  da4a7d899c4a: P2 M Positivity Theory Xgp c algsq LC minor empty  da4a7d899c4a
-- statement:
--   The P2 M Positivity Theory Xgp c algsq LC minor empty  da4a7d899c4a construction uses the P2 M Positivity Theory Xgp c algsq LC minor empty  da4a7d899c4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L59-L61

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
import Theorems.hex_65.hex_09.Thm_P2M_PositivityTheory_Xgp_W_minor_empty__39033770aa2a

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

theorem P2M_PositivityTheory_Xgp_c_algsq_LC_minor_empty__da4a7d899c4a {R : Type} [CommRing R] (h : Matrix (Fin N) (Fin N) R) : minorIJ h ∅ ∅ = 1 := by sorry

alias «PositivityTheory».«Xgp».«c_algsq».«LC».«minor_empty'» := P2M_PositivityTheory_Xgp_c_algsq_LC_minor_empty__da4a7d899c4a
