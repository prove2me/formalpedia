-- Prove2me | Theorems.hex_a3.hex_4f.Thm_CrystallinePoints_Pd_duality_of_surjAll
-- name    : CrystallinePoints.Pd.duality_of_surjAll
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:42:33.084049+00:00
-- url     : https://prove2.me/theorems/a34f29f7-a8ec-5181-ab17-8e44071b3609
-- title:
--   Pd: duality of surj All
-- statement:
--   The Pd construction uses the duality of surj All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/PoincareDeRhamDualityOfCube.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/PoincareDeRhamDualityOfCube.lean#L27-L35

import Mathlib
import Definitions.hex_66.hex_d9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MkEqZeroOfTriv
import Definitions.hex_fe.hex_e1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EpsRedSurjective
import Definitions.hex_14.hex_f0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MemSupOfPullP
import Definitions.hex_8b.hex_ef.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_Pull2ChernClassEqZero
import Definitions.hex_b5.hex_a5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_PerfectRing
import Definitions.hex_7f.hex_38.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_ResSurjD
import Definitions.hex_4f.hex_8c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CrystallineDeRham
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamStructureToFree
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidOfFreeOfCrystallineDeRham
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_PoincareDeRhamDualityOfCube
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd

theorem CrystallinePoints.Pd.duality_of_surjAll (hF : AbelianDeRham.Free) (hH : AbelianDeRham.Hodge) (hB : AbelianDeRham.BaseChange)
    (hS : SurjAll) : AbelianDeRham.Duality := by sorry
