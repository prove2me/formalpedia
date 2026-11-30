-- Prove2me | Theorems.hex_9e.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_extV_exists
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.extV_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:56:00.628697+00:00
-- url     : https://prove2.me/theorems/9e05793a-80c3-57bf-b924-81d2a9fcd004
-- title:
--   Tor: ext V exists
-- statement:
--   The Tor construction uses the ext V exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVGrp.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVGrp.lean#L50-L70

import Definitions.hex_ab.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVStatement
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_HomExtDvrSt
import Definitions.hex_36.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVGrp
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.extV_exists (hHom : HomExtDvrSt) (t t' : SAB H (Sp V)) (tK : SAB H (Sp (FractionRing V)))
    (m : SABMap tK t (spMap (algebraMap V (FractionRing V))))
    (m' : SABMap tK t' (spMap (algebraMap V (FractionRing V)))) :
    ∃ ψ : t.G ⟶ t'.G, IsMonHom ψ ∧ m.φ ≫ ψ.left = m'.φ := by sorry
