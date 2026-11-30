-- Prove2me | Theorems.hex_54.hex_f5.Thm_GlobalTheory_Harm_colAct_mem_rowHighest_iff
-- name    : GlobalTheory.Harm.colAct_mem_rowHighest_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:31:17.07873+00:00
-- url     : https://prove2.me/theorems/54f56bf0-34ca-4c79-bd4a-53b216573920
-- title:
--   Harm: col Act mem row Highest iff
-- statement:
--   The Harm construction uses the col Act mem row Highest iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L466-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L466-L470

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

theorem GlobalTheory.Harm.colAct_mem_rowHighest_iff [DecidableEq κ] (g : T → GL κ R) :
    colAct R T p q κ g P ∈ rowHighest R c c' ↔ P ∈ rowHighest R c c' := by sorry
