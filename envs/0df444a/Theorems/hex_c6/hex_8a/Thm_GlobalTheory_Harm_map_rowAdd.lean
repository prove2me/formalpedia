-- Prove2me | Theorems.hex_c6.hex_8a.Thm_GlobalTheory_Harm_map_rowAdd
-- name    : GlobalTheory.Harm.map_rowAdd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:32:33.431369+00:00
-- url     : https://prove2.me/theorems/c68a8381-3e7e-5247-a5eb-f55a58aab1ed
-- title:
--   Harm: map row Add
-- statement:
--   The Harm construction uses the map row Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L137-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaValues/ExistsMemRowHighestTotalDegreeEqTwo.lean#L137-L146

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

theorem GlobalTheory.Harm.map_rowAdd (f : R →+* S) (t : T) (r r' : Fin p ⊕ Fin q) (s : R) (P : Poly R T p q κ) :
    MvPolynomial.map f (rowAdd t r r' s P) = rowAdd t r r' (f s) (MvPolynomial.map f P) := by sorry
