-- Prove2me | Theorems.hex_d8.hex_ed.Thm_UpperTheory_Gal_LocalSmoothExtension_legBc_of
-- name    : UpperTheory.Gal.LocalSmoothExtension.legBc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:53.537415+00:00
-- url     : https://prove2.me/theorems/d8ed12cb-af12-5580-af56-3586c2036e60
-- title:
--   Local Smooth Extension: leg Bc of
-- statement:
--   The Local Smooth Extension construction uses the leg Bc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PLegBc.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PLegBc.lean#L18-L47

import Mathlib
import Definitions.hex_9b.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_SigmaSplit
import Definitions.hex_e8.hex_36.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PLegBc
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_35.hex_4d.Thm_GlobalTheory_UPel_HT_Gen_BaseChange_exists_gObjMap_pull
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_b3.hex_1a.Thm_P2M_GlobalTheory_LiftBaseChange_spMap_comp__61d589053ff2
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_ed.hex_ca.Thm_P2M_GlobalTheory_TorsionUnram_spMap_comp__2ee7210ab041
import Theorems.hex_7e.hex_d8.Thm_P2M_GlobalTheory_ZH_ClosLift_spMap_comp__f593b0b50e26

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open GlobalTheory.UPel.HT.Gen.BaseChange (down exists_gObjMap_pull spMap_comp')
open UpperTheory.Gal.Int.Geo (IsTrans)
open UpperTheory.Gal.LocalSmoothExtension

theorem UpperTheory.Gal.LocalSmoothExtension.legBc_of :
    MapEq → TransPull → LegBc := by sorry
