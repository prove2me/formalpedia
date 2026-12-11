-- Prove2me | Theorems.hex_bb.hex_7c.Thm_GlobalTheory_PolFan_OffDom_extFun_of_not
-- name    : GlobalTheory.PolFan.OffDom.extFun_of_not
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:47:18.281609+00:00
-- url     : https://prove2.me/theorems/bb7c4ba7-2af0-59df-97f5-3652613d5cc6
-- title:
--   Off Dom: ext Fun of not
-- statement:
--   The Off Dom construction uses the ext Fun of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L212-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L212-L213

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) {n m : ℕ}
variable {H q}
variable {φ : InvFun (𝓞 E)}

theorem GlobalTheory.PolFan.OffDom.extFun_of_not {B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ} (h : ¬ IsDomT H q n B) :
    (extFun H q φ).toFun n B = (InvFun.minVal (𝓞 E)).toFun n B := by sorry
