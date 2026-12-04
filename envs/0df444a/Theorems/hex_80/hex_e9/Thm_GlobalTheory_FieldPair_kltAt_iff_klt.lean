-- Prove2me | Theorems.hex_80.hex_e9.Thm_GlobalTheory_FieldPair_kltAt_iff_klt
-- name    : GlobalTheory.FieldPair.kltAt_iff_klt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:42.283983+00:00
-- url     : https://prove2.me/theorems/80e989cf-9746-5db1-9e49-9996d15ab9d5
-- title:
--   Field Pair: klt At iff klt
-- statement:
--   The Field Pair construction uses the klt At iff klt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L358-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L358-L368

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

theorem GlobalTheory.FieldPair.kltAt_iff_klt [PerfectField k] [LocallyOfFiniteType p] [IsLocallyNoetherian X]
    [GlobalTheory.IsNormalScheme X] (hn : topologicalKrullDim X = n) {Δ : X → ℚ} {x : X}
    {η : RatForms p n} {m : ℕ} {g : X.functionFieldˣ} (hη : η ≠ 0) (hm : 0 < m)
    (h : IsLogEqn p Δ η x m g) : KltAt p n Δ x ↔
      Klt (Cartier.constFn p) n (locRing x) η
        (Finsupp.single (g : X.functionField) (1 / (m : ℚ))) := by sorry
