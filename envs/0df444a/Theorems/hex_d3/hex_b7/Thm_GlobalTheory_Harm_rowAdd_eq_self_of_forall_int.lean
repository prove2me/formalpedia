-- Prove2me | Theorems.hex_d3.hex_b7.Thm_GlobalTheory_Harm_rowAdd_eq_self_of_forall_int
-- name    : GlobalTheory.Harm.rowAdd_eq_self_of_forall_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:33:14.96706+00:00
-- url     : https://prove2.me/theorems/d3b7ae0b-09d2-442b-af82-ac711dee994d
-- title:
--   Harm: row Add eq self of forall int
-- statement:
--   The Harm construction uses the row Add eq self of forall int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L242-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L242-L266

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

theorem GlobalTheory.Harm.rowAdd_eq_self_of_forall_int [IsDomain R] [CharZero R] {t : T} {r r' : Fin p ⊕ Fin q}
    {P : Poly R T p q κ} (h : ∀ s : ℤ, rowAdd t r r' (s : R) P = P) (s : R) :
    rowAdd t r r' s P = P := by sorry
