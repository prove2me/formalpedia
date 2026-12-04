-- Prove2me | Theorems.hex_5c.hex_3f.Thm_GlobalTheory_FieldPair_Model_disc_smul
-- name    : GlobalTheory.FieldPair.Model.disc_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:48:02.580257+00:00
-- url     : https://prove2.me/theorems/5c3fd43a-c692-5018-96e9-8e7af0b682c9
-- title:
--   Model: disc smul
-- statement:
--   The Model construction uses the disc smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L24-L29

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}

theorem GlobalTheory.FieldPair.Model.disc_smul [PerfectField k] {x : Fin n → K} (hx : TrBasis c x) (E : Place c)
    {η : Forms c n} (hη : η ≠ 0) {f : K} (hf : f ≠ 0) (φ : K →₀ ℚ) :
    E.disc (f • η) (φ + Finsupp.single f 1) = E.disc η φ := by sorry
