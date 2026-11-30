-- Prove2me | Theorems.hex_8d.hex_f4.Thm_GlobalTheory_Harm_cross_add_left
-- name    : GlobalTheory.Harm.cross_add_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:01:33.404175+00:00
-- url     : https://prove2.me/theorems/8df42765-cce4-5595-9382-6254523aacbc
-- title:
--   Harm: cross add left
-- statement:
--   The Harm construction uses the cross add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L24-L26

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

theorem GlobalTheory.Harm.cross_add_left (t : T) (a : Fin p) (b : Fin q) (P P' Q : Poly R T p q κ) :
    cross t a b (P + P') Q = cross t a b P Q + cross t a b P' Q := by sorry
