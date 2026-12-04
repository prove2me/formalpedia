-- Prove2me | Theorems.hex_cb.hex_76.Thm_GlobalTheory_PadicFourierLattice_norm_g
-- name    : GlobalTheory.PadicFourierLattice.norm_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:26.965262+00:00
-- url     : https://prove2.me/theorems/cb767309-dc4c-546f-b43b-904a4e762189
-- title:
--   Padic Fourier Lattice: norm g
-- statement:
--   The Padic Fourier Lattice construction uses the norm g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousOfInvariant.lean#L18-L18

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

theorem GlobalTheory.PadicFourierLattice.norm_g : ‖(g : ℚ_[g])‖ = (g : ℝ)⁻¹ := by sorry
