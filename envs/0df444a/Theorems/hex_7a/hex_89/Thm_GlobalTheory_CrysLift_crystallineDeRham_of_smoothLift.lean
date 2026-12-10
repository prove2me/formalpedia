-- Prove2me | Theorems.hex_7a.hex_89.Thm_GlobalTheory_CrysLift_crystallineDeRham_of_smoothLift
-- name    : GlobalTheory.CrysLift.crystallineDeRham_of_smoothLift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:12:40.935483+00:00
-- url     : https://prove2.me/theorems/7a8917f7-a29a-55fa-bcb7-84cc7db33f63
-- title:
--   Crys Lift: crystalline De Rham of smooth Lift
-- statement:
--   The Crys Lift construction uses the crystalline De Rham of smooth Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineEqDeRhamOfSmoothLiftComparison.lean#L72-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineEqDeRhamOfSmoothLiftComparison.lean#L72-L100

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_ab.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineEqDeRhamOfSmoothLiftComparison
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
open CategoryTheory AlgebraicGeometry Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR
open GlobalTheory GlobalTheory.CrysLift
open GlobalTheory.SmoothLift

theorem GlobalTheory.CrysLift.crystallineDeRham_of_smoothLift : GlobalTheory.Published.CrystallineSmoothLift → GlobalTheory.Published.CrystallineDeRham := by sorry
