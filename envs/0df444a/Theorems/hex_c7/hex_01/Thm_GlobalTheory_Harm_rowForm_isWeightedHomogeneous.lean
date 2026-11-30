-- Prove2me | Theorems.hex_c7.hex_01.Thm_GlobalTheory_Harm_rowForm_isWeightedHomogeneous
-- name    : GlobalTheory.Harm.rowForm_isWeightedHomogeneous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:42.65781+00:00
-- url     : https://prove2.me/theorems/c7013424-f308-4fdc-9689-502af86614cd
-- title:
--   Harm: row Form is Weighted Homogeneous
-- statement:
--   The Harm construction uses the row Form is Weighted Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L224-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L224-L227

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
variable [Fintype κ] {M : Type*} [AddCommMonoid M]

theorem GlobalTheory.Harm.rowForm_isWeightedHomogeneous (w : T → Fin p ⊕ Fin q → M) (t : T) (r : Fin p ⊕ Fin q)
    (v : κ → R) : IsWeightedHomogeneous (rowWeight w) (rowForm t r v) (w t r) := by sorry
