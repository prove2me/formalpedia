-- Prove2me | Theorems.hex_8b.hex_4b.Thm_GlobalTheory_Honda_TwistedDivision_step_bound
-- name    : GlobalTheory.Honda.TwistedDivision.step_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:28:40.650933+00:00
-- url     : https://prove2.me/theorems/8b4bcc55-0294-5621-8407-2adeed7735a9
-- title:
--   Twisted Division: step bound
-- statement:
--   The Twisted Division construction uses the step bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormSubLeMaxOfUltrametricField.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormSubLeMaxOfUltrametricField.lean#L39-L50

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.TwistedDivision
variable {K : Type} [NormedField K]
variable (τ : K →+* K) (hτ : ∀ x, ‖τ x‖ = ‖x‖) (π : K) (c : ℕ → K) (hc0 : ‖c 0‖ = 1) (hc : ∀ i, ‖c i‖ ≤ 1)
include hτ hc0
include hc

theorem GlobalTheory.Honda.TwistedDivision.step_bound [IsUltrametricDist K] (hπ : ‖π‖ ≤ 1) (t : ℕ → K) (ht : ∀ j, ‖t j‖ ≤ 1) (m : ℕ) : ‖step τ π c t m‖ ≤ 1 := by sorry
