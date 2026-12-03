-- Prove2me | Theorems.hex_68.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Mem_det_transvection__9512cee3b3af
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Mem_det_transvection__9512cee3b3af
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:30.806002+00:00
-- url     : https://prove2.me/theorems/68f79af0-64c9-55a8-a1a6-911dacc7e354
-- title:
--   P2 M Global Theory Companion Theory Ar PB WMan Mem det transvection  9512cee3b3af: P2 M Global Theory Companion Theory Ar PB WMan Mem det transvection  9512cee3b3af
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB WMan Mem det transvection  9512cee3b3af construction uses the P2 M Global Theory Companion Theory Ar PB WMan Mem det transvection  9512cee3b3af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartThird.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartThird.lean#L22-L24

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_54.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatementStatement
import Definitions.hex_fe.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Mem

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Mem_det_transvection__9512cee3b3af {N : ℕ} {ca cb : Fin N} (hc : ca ≠ cb) (t : ℂ) :
    (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ).det = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«WMan».«Mem».«det_transvection'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Mem_det_transvection__9512cee3b3af
