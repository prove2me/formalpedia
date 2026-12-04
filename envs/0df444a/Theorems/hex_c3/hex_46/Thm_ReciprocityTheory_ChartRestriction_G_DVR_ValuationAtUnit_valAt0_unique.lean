-- Prove2me | Theorems.hex_c3.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ValuationAtUnit_valAt0_unique
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit.valAt0_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:07:03.939815+00:00
-- url     : https://prove2.me/theorems/c346ab09-6edc-5c93-a3ab-0f3095af1837
-- title:
--   Valuation At Unit: val At0 unique
-- statement:
--   The Valuation At Unit construction uses the val At0 unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ValuationAtUnit.lean#L72-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/ValuationAtUnit.lean#L72-L94

import Definitions.hex_7c.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_CrossGlobal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_4e.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationAtUnit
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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit.valAt0_unique {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {H : Geo.Tor.Host E} {t : Geo.Tor.SAB H (Spec (CommRingCat.of V))}
    (P : Geo.Tor.PELUnif (maximalIdeal V) t) (ϖ : V) (hϖ : Irreducible ϖ)
    (v : AddValuation (FractionRing V) (WithTop ℚ)) (hv : ValOver ϖ (FractionRing V) v) {k : ℕ}
    (F : Fam P.D.toPre (FractionRing V) k) (x x' : FractionRing V)
    (hx : ValAt0 P.D (FractionRing V) v k F x) (hx' : ValAt0 P.D (FractionRing V) v k F x') : x = x' := by sorry
