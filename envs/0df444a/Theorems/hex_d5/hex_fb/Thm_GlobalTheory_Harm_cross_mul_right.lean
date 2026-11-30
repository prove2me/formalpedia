-- Prove2me | Theorems.hex_d5.hex_fb.Thm_GlobalTheory_Harm_cross_mul_right
-- name    : GlobalTheory.Harm.cross_mul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:01:08.702541+00:00
-- url     : https://prove2.me/theorems/d5fbba47-54cb-5081-a039-3e957a04f686
-- title:
--   Harm: cross mul right
-- statement:
--   The Harm construction uses the cross mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L37-L40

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

theorem GlobalTheory.Harm.cross_mul_right (t : T) (a : Fin p) (b : Fin q) (P Q Q' : Poly R T p q κ) :
    cross t a b P (Q * Q') = cross t a b P Q * Q' + Q * cross t a b P Q' := by sorry
