-- Prove2me | Theorems.hex_80.hex_0e.Thm_GlobalTheory_PolFan_OffDom_toFun_zeroForm
-- name    : GlobalTheory.PolFan.OffDom.toFun_zeroForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:51:06.271473+00:00
-- url     : https://prove2.me/theorems/800e61b4-19f1-5832-b226-3e2d6b376b3d
-- title:
--   Off Dom: to Fun zero Form
-- statement:
--   The Off Dom construction uses the to Fun zero Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L95-L98

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_27.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OffDom
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {n m : ℕ}

theorem GlobalTheory.PolFan.OffDom.toFun_zeroForm (φ : InvFun (𝓞 E)) (n : ℕ) : φ.toFun n (fun _ _ => 0) = 0 := by sorry
