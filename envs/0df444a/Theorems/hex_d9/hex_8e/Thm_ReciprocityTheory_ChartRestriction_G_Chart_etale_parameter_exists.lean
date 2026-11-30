-- Prove2me | Theorems.hex_d9.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_etale_parameter_exists
-- name    : ReciprocityTheory.ChartRestriction.G.Chart.etale_parameter_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:06.638242+00:00
-- url     : https://prove2.me/theorems/d98ea970-fd40-5e1c-900c-66b15b6b9bd1
-- title:
--   Chart: etale parameter exists
-- statement:
--   The Chart construction uses the etale parameter exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L84-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L84-L104

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]

theorem ReciprocityTheory.ChartRestriction.G.Chart.etale_parameter_exists {R' S : Type} [CommRing R'] [Algebra R R'] (g : R) [IsLocalization.Away g R'] [CommRing S] [Algebra R S] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) R) S] [IsScalarTower R (MvPolynomial (Fin n) R) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) R) S] (ug : IsUnit (algebraMap R S g)) :
    ∃ (_ : Algebra R' S) (_ : IsScalarTower R R' S) (_ : Algebra (MvPolynomial (Fin n) R') S)
      (_ : IsScalarTower R' (MvPolynomial (Fin n) R') S), Algebra.FormallyEtale (MvPolynomial (Fin n) R') S := by sorry
