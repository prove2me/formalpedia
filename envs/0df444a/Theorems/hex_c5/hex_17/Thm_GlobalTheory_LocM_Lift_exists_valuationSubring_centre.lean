-- Prove2me | Theorems.hex_c5.hex_17.Thm_GlobalTheory_LocM_Lift_exists_valuationSubring_centre
-- name    : GlobalTheory.LocM.Lift.exists_valuationSubring_centre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:43:40.156811+00:00
-- url     : https://prove2.me/theorems/c5173201-a127-5e03-ba3e-6067e04a5931
-- title:
--   Lift: exists valuation Subring centre
-- statement:
--   The Lift construction uses the exists valuation Subring centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsValuationSubringCentre.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsValuationSubringCentre.lean#L7-L33

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocToFracAlgebraMap
import Definitions.hex_0f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationSubringCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Lift

theorem GlobalTheory.LocM.Lift.exists_valuationSubring_centre (R : Type) [CommRing R] [IsDomain R] (P : Ideal R)
    [P.IsPrime] :
    ∃ (V : ValuationSubring (FractionRing R)) (ι : R →+* V),
      V.subtype.comp ι = algebraMap R (FractionRing R) ∧
      (∀ r ∈ P, ι r ∈ IsLocalRing.maximalIdeal V) ∧ ∀ r ∉ P, IsUnit (ι r) := by sorry
