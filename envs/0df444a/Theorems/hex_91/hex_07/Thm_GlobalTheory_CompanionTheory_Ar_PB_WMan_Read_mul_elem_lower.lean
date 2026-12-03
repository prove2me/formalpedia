-- Prove2me | Theorems.hex_91.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Read_mul_elem_lower
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Read.mul_elem_lower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:55:27.925526+00:00
-- url     : https://prove2.me/theorems/9107a3b7-9101-5a1e-83f9-de96b00957f3
-- title:
--   Read: mul elem lower
-- statement:
--   The Read construction uses the mul elem lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartFourth.lean#L91-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartFourth.lean#L91-L109

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_4a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartThirdStatement
import Definitions.hex_9e.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourth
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
variable {N : ℕ}
variable {j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Read.mul_elem_lower {L : Matrix (Fin N) (Fin N) ℂ} (hL : IsLowerUni L) (hd : IsBlockDiag j L) {ca cb : Fin N}
    (hlt : ca < cb) (hblk : ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j)) (t : ℂ) :
    IsLowerUni (L * (1 + Matrix.single cb ca t)) ∧ IsBlockDiag j (L * (1 + Matrix.single cb ca t)) := by sorry
