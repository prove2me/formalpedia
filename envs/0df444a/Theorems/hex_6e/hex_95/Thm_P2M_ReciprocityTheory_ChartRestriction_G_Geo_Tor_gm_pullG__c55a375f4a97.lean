-- Prove2me | Theorems.hex_6e.hex_95.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullG__c55a375f4a97
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullG__c55a375f4a97
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:57:20.688567+00:00
-- url     : https://prove2.me/theorems/6e950630-cbfd-46ee-a3ab-971f78b0bbb1
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull G  c55a375f4a97: P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull G  c55a375f4a97
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull G  c55a375f4a97 construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor gm pull G  c55a375f4a97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVHom.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVHom.lean#L31-L39

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y : Scheme.{0}}

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullG__c55a375f4a97 {Z : Scheme.{0}} {M : LB X} (f : Y ⟶ X) (g : Z ⟶ Y) (z : Z) (j j' : PUnit → M.ι)
    (hz : g z ∈ (M.pull f).U j ⊓ (M.pull f).U j') :
    gm g z _ ((M.pull f).g j j') = gm (g ≫ f) z (M.U (j ⟨⟩) ⊓ M.U (j' ⟨⟩)) (M.g (j ⟨⟩) (j' ⟨⟩)) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«gm_pullG'» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullG__c55a375f4a97
