-- Prove2me | Theorems.hex_d8.hex_dd.Thm_GlobalTheory_SiegLoc_siegLocSt_of_siegelToroidalIntegral
-- name    : GlobalTheory.SiegLoc.siegLocSt_of_siegelToroidalIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:04:28.947259+00:00
-- url     : https://prove2.me/theorems/d8dd7f32-f98c-5aa7-83a5-8a59026d2a9b
-- title:
--   Sieg Loc: sieg Loc St of siegel Toroidal Integral
-- statement:
--   The Sieg Loc construction uses the sieg Loc St of siegel Toroidal Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelLocalOfToroidalIntegral.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelLocalOfToroidalIntegral.lean#L21-L40

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_c4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFanStatement
import Definitions.hex_5c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOddLevelCoverStatement
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralFanSiegelBaseChangeStatement
import Definitions.hex_c0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelLocalOfToroidalIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc
open GlobalTheory GlobalTheory.SiegLoc

theorem GlobalTheory.SiegLoc.siegLocSt_of_siegelToroidalIntegral : GlobalTheory.Published.SiegelToroidalIntegral → SiegLocSt := by sorry
