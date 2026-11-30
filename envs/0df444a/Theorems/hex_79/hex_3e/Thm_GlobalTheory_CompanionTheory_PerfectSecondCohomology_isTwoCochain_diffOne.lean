-- Prove2me | Theorems.hex_79.hex_3e.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_isTwoCochain_diffOne
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.isTwoCochain_diffOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:42:02.917122+00:00
-- url     : https://prove2.me/theorems/793ecfb7-3382-41f4-9ccb-3c699ac750f1
-- title:
--   Perfect Second Cohomology: is Two Cochain diff One
-- statement:
--   The Perfect Second Cohomology construction uses the is Two Cochain diff One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L305-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L305-L307

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R k : Type} [CommRing R] [CommRing k] [Algebra R k] {C : Type} [Category.{0} C]
  {F : C ⥤ CommAlgCat.{0} R} {F' : C ⥤ CommAlgCat.{0} k} (m : BC F F')

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.isTwoCochain_diffOne (f : C1 F) : c2 m (d1 F f) = d1 F' (c1 m f) := by sorry
