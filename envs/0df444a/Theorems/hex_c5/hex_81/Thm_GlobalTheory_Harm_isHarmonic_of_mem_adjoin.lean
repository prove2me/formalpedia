-- Prove2me | Theorems.hex_c5.hex_81.Thm_GlobalTheory_Harm_isHarmonic_of_mem_adjoin
-- name    : GlobalTheory.Harm.isHarmonic_of_mem_adjoin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:02:24.355667+00:00
-- url     : https://prove2.me/theorems/c5817716-3c08-4ed1-b234-c7c68dc59dc5
-- title:
--   Harm: is Harmonic of mem adjoin
-- statement:
--   The Harm construction uses the is Harmonic of mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L67-L76

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.isHarmonic_of_mem_adjoin {s : Set (Poly R T p q κ)} (hs : ∀ u ∈ s, IsHarmonic u)
    (h : ∀ t a b, ∀ u ∈ s, ∀ v ∈ s, cross t a b u v = 0) {P : Poly R T p q κ}
    (hP : P ∈ Algebra.adjoin R s) : IsHarmonic P := by sorry
