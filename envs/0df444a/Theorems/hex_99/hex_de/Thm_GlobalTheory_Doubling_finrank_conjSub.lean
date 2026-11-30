-- Prove2me | Theorems.hex_99.hex_de.Thm_GlobalTheory_Doubling_finrank_conjSub
-- name    : GlobalTheory.Doubling.finrank_conjSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:51.760695+00:00
-- url     : https://prove2.me/theorems/99de7186-8391-48db-b9b9-a6155c5a988b
-- title:
--   Doubling: finrank conj Sub
-- statement:
--   The Doubling construction uses the finrank conj Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaximalIsotropicDoubled.lean#L35-L46

import Mathlib
import Definitions.hex_b0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaximalIsotropicDoubled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Doubling
variable {E : Type} [Field E] {r : ℕ}

theorem GlobalTheory.Doubling.finrank_conjSub (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (S : Submodule E (Fin r → E)) :
    Module.finrank E (conjSub c S) = Module.finrank E S := by sorry
