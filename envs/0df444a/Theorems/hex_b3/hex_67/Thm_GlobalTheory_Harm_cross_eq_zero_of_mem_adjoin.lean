-- Prove2me | Theorems.hex_b3.hex_67.Thm_GlobalTheory_Harm_cross_eq_zero_of_mem_adjoin
-- name    : GlobalTheory.Harm.cross_eq_zero_of_mem_adjoin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:02:02.865441+00:00
-- url     : https://prove2.me/theorems/b3679dfc-3467-42aa-af22-9722cc2e22d9
-- title:
--   Harm: cross eq zero of mem adjoin
-- statement:
--   The Harm construction uses the cross eq zero of mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L53-L65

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

theorem GlobalTheory.Harm.cross_eq_zero_of_mem_adjoin (t : T) (a : Fin p) (b : Fin q) {s s' : Set (Poly R T p q κ)}
    (h : ∀ u ∈ s, ∀ v ∈ s', cross t a b u v = 0) {P Q : Poly R T p q κ}
    (hP : P ∈ Algebra.adjoin R s) (hQ : Q ∈ Algebra.adjoin R s') : cross t a b P Q = 0 := by sorry
