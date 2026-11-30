-- Prove2me | Theorems.hex_5b.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_extV_genIso__72d4256c3e88
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_extV_genIso__72d4256c3e88
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:56:07.571858+00:00
-- url     : https://prove2.me/theorems/5bb2dd17-673e-5ee3-bd5c-54fcae5a857b
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor ext V gen Iso  72d4256c3e88: P2 M Reciprocity Theory Chart Restriction G Geo Tor ext V gen Iso  72d4256c3e88
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor ext V gen Iso  72d4256c3e88 construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor ext V gen Iso  72d4256c3e88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVGrp.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVGrp.lean#L24-L28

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

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_extV_genIso__72d4256c3e88 (t : SAB H (Sp V)) (tK : SAB H (Sp (FractionRing V)))
    (m : SABMap tK t (spMap (algebraMap V (FractionRing V)))) :
    ∃ ko : tK.G ≅ genFibre V t.G, IsMonHom ko.hom ∧
      ko.hom.left ≫ pullback.fst t.G.hom (specMap V (FractionRing V)) = m.φ := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«extV_genIso'» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_extV_genIso__72d4256c3e88
