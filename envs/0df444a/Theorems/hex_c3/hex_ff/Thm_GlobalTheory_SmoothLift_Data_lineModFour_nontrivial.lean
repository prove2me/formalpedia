-- Prove2me | Theorems.hex_c3.hex_ff.Thm_GlobalTheory_SmoothLift_Data_lineModFour_nontrivial
-- name    : GlobalTheory.SmoothLift.Data.lineModFour_nontrivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:44:14.682592+00:00
-- url     : https://prove2.me/theorems/c3ffcfa4-b7f1-5854-b5f7-c4da6e11a707
-- title:
--   Data: line Mod Four nontrivial
-- statement:
--   The Data construction uses the line Mod Four nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BijectiveCechDeRhamComparisonDegreeOne.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BijectiveCechDeRhamComparisonDegreeOne.lean#L92-L106

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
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
open CategoryTheory AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmoothLift
attribute [instance] Data.ring

theorem GlobalTheory.SmoothLift.Data.lineModFour_nontrivial : Nontrivial (HH1 Data.lineModFour.s) := by sorry
