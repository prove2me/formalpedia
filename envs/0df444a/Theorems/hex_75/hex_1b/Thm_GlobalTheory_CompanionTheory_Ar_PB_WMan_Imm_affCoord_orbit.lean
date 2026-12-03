-- Prove2me | Theorems.hex_75.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_affCoord_orbit
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.affCoord_orbit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T03:57:42.259525+00:00
-- url     : https://prove2.me/theorems/751b9b3e-0d1e-5893-84b3-7ae220568bb7
-- title:
--   Imm: aff Coord orbit
-- statement:
--   The Imm construction uses the aff Coord orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L17-L22

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_f1.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourthStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {κ : Type} [Fintype κ] {ρ : κ → Type} [∀ k, Fintype (ρ k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.affCoord_orbit (p : (k : κ) → ρ k) {z z' : (Σ k, ρ k) → ℂ} (h : SameOrbit z z') :
    affCoord p z = affCoord p z' := by sorry
