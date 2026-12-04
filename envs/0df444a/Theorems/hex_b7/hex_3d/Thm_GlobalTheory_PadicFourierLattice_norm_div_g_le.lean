-- Prove2me | Theorems.hex_b7.hex_3d.Thm_GlobalTheory_PadicFourierLattice_norm_div_g_le
-- name    : GlobalTheory.PadicFourierLattice.norm_div_g_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:19.971686+00:00
-- url     : https://prove2.me/theorems/b73d5cb4-4fad-5e9b-9b3c-91d1ebc73a60
-- title:
--   Padic Fourier Lattice: norm div g le
-- statement:
--   The Padic Fourier Lattice construction uses the norm div g le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L24-L26

import Mathlib
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PadicFourierLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {g : ℕ} [hg : Fact g.Prime] {n : ℕ}

theorem GlobalTheory.PadicFourierLattice.norm_div_g_le {x : ℚ_[g]} (h : ‖x‖ < 1) : ‖x / (g : ℚ_[g])‖ ≤ 1 := by sorry
