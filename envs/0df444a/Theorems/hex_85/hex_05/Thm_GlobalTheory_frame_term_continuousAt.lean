-- Prove2me | Theorems.hex_85.hex_05.Thm_GlobalTheory_frame_term_continuousAt
-- name    : GlobalTheory.frame_term_continuousAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:39.331648+00:00
-- url     : https://prove2.me/theorems/85056b47-9506-589c-a0b1-e685628aba75
-- title:
--   Global Theory: frame term continuous At
-- statement:
--   The Global Theory construction uses the frame term continuous At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingSectionQuotientLimit.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonvanishingSectionQuotientLimit.lean#L7-L21

import Mathlib
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open GlobalTheory

theorem GlobalTheory.frame_term_continuousAt {X : Type} [TopologicalSpace X] (ρ : ℝ × ℝ → ℝ) (hρ : Continuous ρ)
    (a : ℝ × ℝ → ℂ) (c : X → ℂ) (p : X → ℝ × ℝ) (hp : Continuous p) (x : X)
    (h : p x ∈ tsupport ρ → ContinuousAt a (p x) ∧ ContinuousAt c x) :
    ContinuousAt (fun y => (ρ (p y) : ℂ) * a (p y) * c y) x := by sorry
