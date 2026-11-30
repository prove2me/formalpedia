-- Prove2me | Theorems.hex_9a.hex_61.Thm_GlobalTheory_Harm_isHarmonic_of_mem_supported
-- name    : GlobalTheory.Harm.isHarmonic_of_mem_supported
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:02:15.28019+00:00
-- url     : https://prove2.me/theorems/9a614363-f62f-4fd6-a686-1b8ee0829a3a
-- title:
--   Harm: is Harmonic of mem supported
-- statement:
--   The Harm construction uses the is Harmonic of mem supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L158-L170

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

theorem GlobalTheory.Harm.isHarmonic_of_mem_supported {s : Set (Var T p q κ)}
    (h : ∀ t a b k, xVar t a k ∈ s → yVar t b k ∉ s) {P : Poly R T p q κ}
    (hP : P ∈ supported R s) : IsHarmonic P := by sorry
