-- Prove2me | Theorems.hex_af.hex_6c.Thm_GlobalTheory_PolFan_CarDim_exists_isCarrierDim
-- name    : GlobalTheory.PolFan.CarDim.exists_isCarrierDim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:38:48.228976+00:00
-- url     : https://prove2.me/theorems/af6c5f6c-096c-562a-81af-2bba9d09e8ce
-- title:
--   Car Dim: exists is Carrier Dim
-- statement:
--   The Car Dim construction uses the exists is Carrier Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantCarrierDimPolyFan.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantCarrierDimPolyFan.lean#L29-L52

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_ef.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralPolarisationFaceCutIsCellStatement
import Definitions.hex_ab.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCellQuotientByRadicalOfMemConeStatement
import Definitions.hex_57.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellOfQuotientCellRadicalPullbackStatement
import Definitions.hex_f1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimInvFunHostFixingAutInvariantStatement
import Definitions.hex_57.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantCarrierDimPolyFan
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim

theorem GlobalTheory.PolFan.CarDim.exists_isCarrierDim : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q ψ → IsTwInv H ψ → ∃ lab : InvFun (𝓞 E), IsTwInv H lab ∧ IsCarrierDim H.bar q ψ lab := by sorry
