-- Prove2me | Theorems.hex_95.hex_56.Thm_GlobalTheory_Harm_mem_rowHighest_iff_of_charZero
-- name    : GlobalTheory.Harm.mem_rowHighest_iff_of_charZero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:33:25.659973+00:00
-- url     : https://prove2.me/theorems/955601cd-259e-4b79-b8e5-ef23189209d7
-- title:
--   Harm: mem row Highest iff of char Zero
-- statement:
--   The Harm construction uses the mem row Highest iff of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L349-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L349-L360

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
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
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
variable {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ} {P : Poly R T p q κ}

theorem GlobalTheory.Harm.mem_rowHighest_iff_of_charZero [IsDomain R] [CharZero R] :
    P ∈ rowHighest R c c' ↔ IsHarmonic P ∧
    (∀ t a, ∀ m ∈ P.support, ∑ k, m (xVar t a k) = partOf (c t) a) ∧
    (∀ t b, ∀ m ∈ P.support, ∑ k, m (yVar t b k) = partOf (c' t) b) ∧
    (∀ t a b, a < b → ∀ s : R, rowAddX t a b s P = P) ∧
    ∀ t a b, a < b → ∀ s : R, rowAddY t a b s P = P := by sorry
