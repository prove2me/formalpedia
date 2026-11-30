-- Prove2me | Theorems.hex_a0.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_H1_CanonicalLiftEigen_tr_aF
-- name    : ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftEigen.tr_aF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:04:26.281241+00:00
-- url     : https://prove2.me/theorems/a0e16dcb-7da1-5d05-9582-2ce76b051390
-- title:
--   Canonical Lift Eigen: tr a F
-- statement:
--   The Canonical Lift Eigen construction uses the tr a F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/CanonicalLiftEigen.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/CanonicalLiftEigen.lean#L20-L32

import Definitions.hex_5c.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftValuation
import Definitions.hex_4d.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftEigen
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftEigen
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]

theorem ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftEigen.tr_aF (oa : D.toPre.OAct O) (a : O) (b : TF (R := V) F ⟶ D.toPre.P.A) (z : D.toPre.X)
    (hb : b ≫ oa.onB.act a = cP D.toPre _ (-z)) :
    DegPre.trPt D.toPre F b ≫ aF D F oa a = aF D F oa a ≫ DegPre.trF D.toPre F (-z) := by sorry
