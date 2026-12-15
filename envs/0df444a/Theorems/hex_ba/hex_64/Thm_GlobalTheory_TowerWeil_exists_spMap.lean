-- Prove2me | Theorems.hex_ba.hex_64.Thm_GlobalTheory_TowerWeil_exists_spMap
-- name    : GlobalTheory.TowerWeil.exists_spMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:03.262208+00:00
-- url     : https://prove2.me/theorems/ba64e742-4ce9-58d2-b4b5-edba8d4d9cd5
-- title:
--   Tower Weil: exists sp Map
-- statement:
--   The Tower Weil construction uses the exists sp Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfPowEqOne.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfPowEqOne.lean#L108-L109

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfPowEqOne
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_FamGlue_exists_spMap
import Theorems.hex_59.hex_34.Thm_GlobalTheory_FrameCmp_exists_spMap
import Theorems.hex_5f.hex_fe.Thm_GlobalTheory_LevCover_exists_spMap
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_51.hex_83.Thm_GlobalTheory_Reg_CellChart_exists_spMap
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_SqZero_exists_spMap
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ZM_CoordChart_exists_spMap
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_29.hex_85.Thm_GlobalTheory_ZM_OpenFamily_exists_spMap
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap
import Theorems.hex_9a.hex_8b.Thm_GlobalTheory_ZM_UnivProp_exists_spMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegelTor
noncomputable section
open GlobalTheory GlobalTheory.TowerWeil
open GlobalTheory.CechPic GlobalTheory.DiagPairing

theorem GlobalTheory.TowerWeil.exists_spMap {R K : Type} [CommRing R] [CommRing K] (x : Sp K ⟶ Sp R) : ∃ f : R →+* K, spMap f = x := by sorry
