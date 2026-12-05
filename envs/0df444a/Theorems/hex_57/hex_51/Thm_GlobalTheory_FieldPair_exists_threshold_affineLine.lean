-- Prove2me | Theorems.hex_57.hex_51.Thm_GlobalTheory_FieldPair_exists_threshold_affineLine
-- name    : GlobalTheory.FieldPair.exists_threshold_affineLine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:03:33.422322+00:00
-- url     : https://prove2.me/theorems/575162f9-a7f8-529e-9c9f-c85b01e6aad5
-- title:
--   Field Pair: exists threshold affine Line
-- statement:
--   The Field Pair construction uses the exists threshold affine Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L378-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L378-L396

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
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

theorem GlobalTheory.FieldPair.exists_threshold_affineLine [PerfectField k] :
    ∃ (R : Subring (Sp (Polynomial k)).functionField)
      (η : Forms (Cartier.constFn (spMap (algebraMap k (Polynomial k)))) 1)
      (t : (Sp (Polynomial k)).functionField),
      IsLocModel (Cartier.constFn (spMap (algebraMap k (Polynomial k)))) R ∧
      ∀ s : ℚ, (Klt _ 1 R η (Finsupp.single t s) ↔ s < 1) ∧
        (EffAt _ 1 R η (Finsupp.single t s) ↔ 0 ≤ s) := by sorry
