-- Prove2me | Theorems.hex_9f.hex_0f.Thm_GlobalTheory_PolFan_TameZ_toFun_zeroForm
-- name    : GlobalTheory.PolFan.TameZ.toFun_zeroForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:14:48.026462+00:00
-- url     : https://prove2.me/theorems/9f0fd155-b5f4-50fa-9cff-9ab593f0de1e
-- title:
--   Tame Z: to Fun zero Form
-- statement:
--   The Tame Z construction uses the to Fun zero Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTamePolyhedralFan.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTamePolyhedralFan.lean#L68-L71

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_27.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransfer
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Theorems.hex_80.hex_0e.Thm_GlobalTheory_PolFan_OffDom_toFun_zeroForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.TameZ
variable {g n m : ℕ}

theorem GlobalTheory.PolFan.TameZ.toFun_zeroForm (φ : InvFun ℤ) (n : ℕ) : φ.toFun n (fun _ _ => 0) = 0 := by sorry
