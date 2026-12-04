-- Prove2me | Theorems.hex_7a.hex_da.Thm_GlobalTheory_FieldPair_kltAt_iff_exists_klt
-- name    : GlobalTheory.FieldPair.kltAt_iff_exists_klt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:03:55.364107+00:00
-- url     : https://prove2.me/theorems/7ada0cb6-ab97-5983-9864-6ccb4171412a
-- title:
--   Field Pair: klt At iff exists klt
-- statement:
--   The Field Pair construction uses the klt At iff exists klt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L345-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L345-L356

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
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
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
variable {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k} {n : ℕ}

theorem GlobalTheory.FieldPair.kltAt_iff_exists_klt (Δ : X → ℚ) (x : X) : KltAt p n Δ x ↔
    ∃ (η : RatForms p n) (m : ℕ) (g : X.functionFieldˣ), 0 < m ∧ IsLogEqn p Δ η x m g ∧
      Klt (Cartier.constFn p) n (locRing x) η
        (Finsupp.single (g : X.functionField) (1 / (m : ℚ))) := by sorry
