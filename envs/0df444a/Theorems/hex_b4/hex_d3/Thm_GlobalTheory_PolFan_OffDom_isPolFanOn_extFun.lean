-- Prove2me | Theorems.hex_b4.hex_d3.Thm_GlobalTheory_PolFan_OffDom_isPolFanOn_extFun
-- name    : GlobalTheory.PolFan.OffDom.isPolFanOn_extFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:53:42.035152+00:00
-- url     : https://prove2.me/theorems/b4d3a404-04b4-5c94-89c7-b956f4269fd7
-- title:
--   Off Dom: is Pol Fan On ext Fun
-- statement:
--   The Off Dom construction uses the is Pol Fan On ext Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L297-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L297-L325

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {q : ℕ} {φ : InvFun (𝓞 E)}

theorem GlobalTheory.PolFan.OffDom.isPolFanOn_extFun {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X]
    (hX : Module.finrank (𝓞 E) X ≤ q) (h : IsPolFanOn H.bar φ X) : IsPolFanOn H.bar (extFun H q φ) X := by sorry
