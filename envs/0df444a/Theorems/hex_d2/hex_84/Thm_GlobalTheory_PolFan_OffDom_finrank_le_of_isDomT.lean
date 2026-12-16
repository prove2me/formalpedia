-- Prove2me | Theorems.hex_d2.hex_84.Thm_GlobalTheory_PolFan_OffDom_finrank_le_of_isDomT
-- name    : GlobalTheory.PolFan.OffDom.finrank_le_of_isDomT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:54:55.29193+00:00
-- url     : https://prove2.me/theorems/d2843a8e-8609-559c-845b-384f843b09f3
-- title:
--   Off Dom: finrank le of is Dom T
-- statement:
--   The Off Dom construction uses the finrank le of is Dom T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L350-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExtensionConeTransfer.lean#L350-L393

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_27.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransfer
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.PolFan.OffDom.finrank_le_of_isDomT {X : Type} [AddCommGroup X] [Module (𝓞 E) X] {be : LinearMap.BilinForm ℤ X}
    (hpos : ∀ y, y ≠ 0 → 0 < be y y) {n : ℕ} {r : (Fin n → 𝓞 E) →ₗ[𝓞 E] X} (hr : Function.Surjective r)
    (h : IsDomT H q n fun a b => (be (r a) (r b) : ℝ)) : Module.finrank (𝓞 E) X ≤ q := by sorry
