-- Prove2me | Theorems.hex_bd.hex_6b.Thm_GlobalTheory_Harm_rowHighest_le_homogeneousSubmodule
-- name    : GlobalTheory.Harm.rowHighest_le_homogeneousSubmodule
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:00:59.924478+00:00
-- url     : https://prove2.me/theorems/bd6b2d4d-19ea-5b1f-869d-2be078e27f81
-- title:
--   Harm: row Highest le homogeneous Submodule
-- statement:
--   The Harm construction uses the row Highest le homogeneous Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L411-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L411-L413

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
variable (R c c')

theorem GlobalTheory.Harm.rowHighest_le_homogeneousSubmodule [Fintype T] :
    rowHighest R c c' ≤ homogeneousSubmodule (Var T p q κ) R (typeDegree c c') := by sorry
