-- Prove2me | Theorems.hex_ba.hex_cd.Thm_GlobalTheory_DivGlue_resG_app
-- name    : GlobalTheory.DivGlue.resG_app
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:54:49.435772+00:00
-- url     : https://prove2.me/theorems/bacdef2e-a0a1-59d7-982f-6e1f3e12ef39
-- title:
--   Div Glue: res G app
-- statement:
--   The Div Glue construction uses the res G app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSectionUnitStalk.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSectionUnitStalk.lean#L12-L20

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_98.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSectionUnitStalk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.DivGlue
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (resG exists_chart)

theorem GlobalTheory.DivGlue.resG_app {Y Z : Scheme.{0}} (ι : Y ⟶ Z) {U U' : Z.Opens} (e : U' ≤ U) {V : Y.Opens}
    (h : V ≤ ι ⁻¹ᵁ U') (h' : V ≤ ι ⁻¹ᵁ U) (x : Γ(Z, U)) :
    resG Y h' ((ι.app U).hom x) = resG Y h ((ι.app U').hom (resG Z e x)) := by sorry
