-- Prove2me | Theorems.hex_65.hex_05.Thm_GlobalTheory_GLm_Stages_stages
-- name    : GlobalTheory.GLm.Stages.stages
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:41:17.658944+00:00
-- url     : https://prove2.me/theorems/6505935a-75b8-577b-98e4-d27390a1644e
-- title:
--   Stages: stages
-- statement:
--   The Stages construction uses the stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L33-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L33-L78

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical

theorem GlobalTheory.GLm.Stages.stages {G G' : Type} [Group G] [Group G'] [Fintype G] [Fintype G'] (P : Subgroup G) (P' : Subgroup G')
    (π : G → G') (hmul : ∀ a ∈ P, ∀ b ∈ P, π (a * b) = π a * π b) (N : ℕ)
    (fib : ∀ h : G' → ℂ, (∑ p, if p ∈ P then h (π p) else 0) = (N : ℂ) * ∑ y, h y)
    (θ : G → ℂ) (hθ : ∀ q ∈ P, π q ∈ P' → ∀ z ∈ P, π z ∈ P' → θ (q⁻¹ * z * q) = θ z)
    (F : G → ℂ) (F' : G' → ℂ) (hF : ∀ w ∈ P, F w = if π w ∈ P' then F' (π w) * θ w else 0)
    (x : G) (hx : x ∈ P) :
    ((Finset.univ.filter fun p => p ∈ P ∧ π p ∈ P').card : ℂ) * (∑ y, if y ∈ P then F (y⁻¹ * x * y) else 0) =
      N * ∑ y, if y ∈ P ∧ π (y⁻¹ * x * y) ∈ P' then
        (∑ y', if y' ∈ P' then F' (y'⁻¹ * π (y⁻¹ * x * y) * y') else 0) * θ (y⁻¹ * x * y) else 0 := by sorry
