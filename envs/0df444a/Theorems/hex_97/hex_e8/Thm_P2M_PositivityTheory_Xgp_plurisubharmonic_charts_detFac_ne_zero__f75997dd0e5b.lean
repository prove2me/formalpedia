-- Prove2me | Theorems.hex_97.hex_e8.Thm_P2M_PositivityTheory_Xgp_plurisubharmonic_charts_detFac_ne_zero__f75997dd0e5b
-- name    : P2M_PositivityTheory_Xgp_plurisubharmonic_charts_detFac_ne_zero__f75997dd0e5b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:43:30.988553+00:00
-- url     : https://prove2.me/theorems/97e8e189-5890-5660-b1c4-9285b3b161ac
-- title:
--   P2 M Positivity Theory Xgp plurisubharmonic charts det Fac ne zero  f75997dd0e5b: P2 M Positivity Theory Xgp plurisubharmonic charts det Fac ne zero  f75997dd0e5b
-- statement:
--   The P2 M Positivity Theory Xgp plurisubharmonic charts det Fac ne zero  f75997dd0e5b construction uses the P2 M Positivity Theory Xgp plurisubharmonic charts det Fac ne zero  f75997dd0e5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorIJOneSelf.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorIJOneSelf.lean#L118-L128

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_d9.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecompositionStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Definitions.hex_68.hex_76.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJOneSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.plurisubharmonic_charts
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical

theorem P2M_PositivityTheory_Xgp_plurisubharmonic_charts_detFac_ne_zero__f75997dd0e5b {N j : ℕ} (hj : j ≤ N) (i : Fin N) {H : Matrix (Fin N) (Fin N) ℂ}
    (hb : IsBlockDiag j H) (hd : H.det ≠ 0) : detFac j i H ≠ 0 := by sorry

alias «PositivityTheory».«Xgp».«plurisubharmonic_charts».«detFac_ne_zero'» := P2M_PositivityTheory_Xgp_plurisubharmonic_charts_detFac_ne_zero__f75997dd0e5b
