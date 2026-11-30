-- Prove2me | Theorems.hex_b4.hex_fe.Thm_P2M_GlobalTheory_Bergman_finrank_le_of_finite__57cc8b044614
-- name    : P2M_GlobalTheory_Bergman_finrank_le_of_finite__57cc8b044614
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:07.77265+00:00
-- url     : https://prove2.me/theorems/b4fe5bcc-5a47-56f9-9e4a-1616189383d4
-- title:
--   P2 M Global Theory Bergman finrank le of finite  57cc8b044614: P2 M Global Theory Bergman finrank le of finite  57cc8b044614
-- statement:
--   The P2 M Global Theory Bergman finrank le of finite  57cc8b044614 construction uses the P2 M Global Theory Bergman finrank le of finite  57cc8b044614 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/FiniteAndFinrankLeOfPointwise.lean#L101-L114

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem P2M_GlobalTheory_Bergman_finrank_le_of_finite__57cc8b044614 [IsFiniteMeasure μ] [FiniteDimensional ℂ V]
    [∀ x, FiniteDimensional ℂ (E x)] {r : ℕ} (hr : ∀ x, finrank ℂ (E x) ≤ r)
    (l : ∀ x, V →ₗ[ℂ] E x) (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hnorm : ∀ f, ‖f‖ ^ 2 = ∫ x, ‖l x f‖ ^ 2 ∂μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f x, ‖l x f‖ ^ 2 ≤ C * ‖f‖ ^ 2) :
    (finrank ℂ V : ℝ) ≤ r * C * μ.real Set.univ := by sorry

alias «GlobalTheory».«Bergman».«finrank_le_of_finite'» := P2M_GlobalTheory_Bergman_finrank_le_of_finite__57cc8b044614
