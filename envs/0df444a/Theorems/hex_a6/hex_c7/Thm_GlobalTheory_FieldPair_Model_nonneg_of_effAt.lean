-- Prove2me | Theorems.hex_a6.hex_c7.Thm_GlobalTheory_FieldPair_Model_nonneg_of_effAt
-- name    : GlobalTheory.FieldPair.Model.nonneg_of_effAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:48:03.10118+00:00
-- url     : https://prove2.me/theorems/a6c7b5a0-3542-5799-8b3b-c8a03bb5c0d9
-- title:
--   Model: nonneg of eff At
-- statement:
--   The Model construction uses the nonneg of eff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPlacePlane.lean#L105-L112

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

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
variable {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}

theorem GlobalTheory.FieldPair.Model.nonneg_of_effAt {Δ : X → ℚ} {η : RatForms p n} {x z : X} {m : ℕ}
    {g : X.functionFieldˣ} (h : IsLogEqn p Δ η x m g) (hm : 0 < m)
    (he : EffAt (Cartier.constFn p) n (locRing x) η
      (Finsupp.single (g : X.functionField) (1 / (m : ℚ))))
    {E : DivOver p} (hE : E.IsAt z) (hz : z ⤳ x) : 0 ≤ Δ z := by sorry
