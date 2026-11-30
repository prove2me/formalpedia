-- Prove2me | Theorems.hex_8f.hex_8a.Thm_GlobalTheory_Harm_colSubst_isWeightedHomogeneous
-- name    : GlobalTheory.Harm.colSubst_isWeightedHomogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:15:59.776744+00:00
-- url     : https://prove2.me/theorems/8f8ac454-bc71-4e33-ac10-9f803bfbd862
-- title:
--   Harm: col Subst is Weighted Homogeneous
-- statement:
--   The Harm construction uses the col Subst is Weighted Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L348-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L348-L360

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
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
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] [Fintype κ'] [Fintype κ'']
omit [Fintype κ]

theorem GlobalTheory.Harm.colSubst_isWeightedHomogeneous {M : Type*} [AddCommMonoid M] (w : T → Fin p ⊕ Fin q → M)
    (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) {P : Poly R T p q κ} {m : M}
    (hP : IsWeightedHomogeneous (rowWeight w) P m) :
    IsWeightedHomogeneous (rowWeight w) (colSubst A B P) m := by sorry
