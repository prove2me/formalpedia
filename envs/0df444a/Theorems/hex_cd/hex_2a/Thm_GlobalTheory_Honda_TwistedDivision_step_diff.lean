-- Prove2me | Theorems.hex_cd.hex_2a.Thm_GlobalTheory_Honda_TwistedDivision_step_diff
-- name    : GlobalTheory.Honda.TwistedDivision.step_diff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:29:23.885928+00:00
-- url     : https://prove2.me/theorems/cd2a4bbb-6bdf-4c0a-a180-e78e15027b58
-- title:
--   Twisted Division: step diff
-- statement:
--   The Twisted Division construction uses the step diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormSubLeMaxOfUltrametricField.lean#L53-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormSubLeMaxOfUltrametricField.lean#L53-L75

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

theorem GlobalTheory.Honda.TwistedDivision.step_diff [IsUltrametricDist K] (t t' : ℕ → K) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ j, ‖t j - t' j‖ ≤ ε) (m : ℕ) :
    ‖step τ π c t m - step τ π c t' m‖ ≤ ‖π‖ * ε := by sorry
