-- Prove2me | Theorems.hex_9e.hex_d6.Thm_GlobalTheory_FieldPair_exists_place_isPrimeOf_of_height_eq_one
-- name    : GlobalTheory.FieldPair.exists_place_isPrimeOf_of_height_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:53:32.463732+00:00
-- url     : https://prove2.me/theorems/9ed68690-0feb-594f-b116-b379184992c1
-- title:
--   Field Pair: exists place is Prime Of of height eq one
-- statement:
--   The Field Pair construction uses the exists place is Prime Of of height eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceIsPrimeOfOfHeightOneNormalLocalModel.lean#L9-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPlaceIsPrimeOfOfHeightOneNormalLocalModel.lean#L9-L86

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_de.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceIsPrimeOfOfHeightOneNormalLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldPair
open GlobalTheory GlobalTheory.FieldPair

theorem GlobalTheory.FieldPair.exists_place_isPrimeOf_of_height_eq_one {K : Type} [Field K] (cK : ℂ →+* K)
    (R : Subring K) (hR : IsLocModel cK R) (hic : IsIntegrallyClosed R) (p : Ideal R)
    (hpp : p.IsPrime) (hp : p.height = 1) :
    ∃ P0 : Place cK, P0.IsPrimeOf R ∧ ∀ g : R, g ≠ 0 → (P0.ord (g : K) = 0 ↔ g ∉ p) := by sorry
