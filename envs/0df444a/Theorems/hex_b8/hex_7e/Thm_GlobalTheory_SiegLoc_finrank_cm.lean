-- Prove2me | Theorems.hex_b8.hex_7e.Thm_GlobalTheory_SiegLoc_finrank_cm
-- name    : GlobalTheory.SiegLoc.finrank_cm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:00:49.143285+00:00
-- url     : https://prove2.me/theorems/b87e2ff6-aed9-524c-98f9-07058bc592df
-- title:
--   Sieg Loc: finrank cm
-- statement:
--   The Sieg Loc construction uses the finrank cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelLocalOfToroidalIntegral.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelLocalOfToroidalIntegral.lean#L15-L19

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

theorem GlobalTheory.SiegLoc.finrank_cm (E : Type) [Field E] [NumberField E] [IsCMField E] :
    2 ≤ Module.finrank ℚ E ∧ 2 ∣ Module.finrank ℚ E := by sorry
