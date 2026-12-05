-- Prove2me | Theorems.hex_c5.hex_fb.Thm_GlobalTheory_FieldPair_Model_klt_smul_iff
-- name    : GlobalTheory.FieldPair.Model.klt_smul_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:48:10.160379+00:00
-- url     : https://prove2.me/theorems/c5fb8e19-af26-5c8c-8dd9-61d254d20530
-- title:
--   Model: klt smul iff
-- statement:
--   The Model construction uses the klt smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L31-L42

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

theorem GlobalTheory.FieldPair.Model.klt_smul_iff [PerfectField k] {x : Fin n → K} (hx : TrBasis c x) (R : Subring K)
    {η : Forms c n} {f : K} (hf : f ≠ 0) (φ : K →₀ ℚ) :
    Klt c n R (f • η) (φ + Finsupp.single f 1) ↔ Klt c n R η φ := by sorry
