-- Prove2me | Theorems.hex_d6.hex_56.Thm_GlobalTheory_FieldPair_trBasis_fractionRing
-- name    : GlobalTheory.FieldPair.trBasis_fractionRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:40.412433+00:00
-- url     : https://prove2.me/theorems/d656757c-b5f0-54a6-9f39-8aa7e2fa9b6d
-- title:
--   Field Pair: tr Basis fraction Ring
-- statement:
--   The Field Pair construction uses the tr Basis fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L398-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsLocModelIsPrimeOf.lean#L398-L411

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

theorem GlobalTheory.FieldPair.trBasis_fractionRing (n : ℕ) :
    TrBasis (algebraMap k (FractionRing (MvPolynomial (Fin n) k)))
      fun i => algebraMap (MvPolynomial (Fin n) k) _ (MvPolynomial.X i) := by sorry
