-- Prove2me | Theorems.hex_8d.hex_4e.Thm_GlobalTheory_FieldPair_effAt_uniformiser_iff
-- name    : GlobalTheory.FieldPair.effAt_uniformiser_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:19.664579+00:00
-- url     : https://prove2.me/theorems/8d4e0250-5678-541b-811f-ee8c89bff412
-- title:
--   Field Pair: eff At uniformiser iff
-- statement:
--   The Field Pair construction uses the eff At uniformiser iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L205-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L205-L212

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const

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
variable {c : k →+* K} {n : ℕ} {R R' : Subring K} {η : Forms c n} {φ : K →₀ ℚ}

theorem GlobalTheory.FieldPair.effAt_uniformiser_iff (E : Place c) {ω : Forms E.const n} (hω : IsFreeGen E.ring ω)
    {t : E.ring} (ht : Irreducible t) (s : ℚ) :
    EffAt c n E.ring.toSubring (E.toRat n ω) (Finsupp.single (t : K) s) ↔ 0 ≤ s := by sorry
