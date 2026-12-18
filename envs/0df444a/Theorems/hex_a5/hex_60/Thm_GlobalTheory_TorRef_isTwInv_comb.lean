-- Prove2me | Theorems.hex_a5.hex_60.Thm_GlobalTheory_TorRef_isTwInv_comb
-- name    : GlobalTheory.TorRef.isTwInv_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:14.742382+00:00
-- url     : https://prove2.me/theorems/a5604ef7-6d05-505d-b21c-fcd4b8b75673
-- title:
--   Tor Ref: is Tw Inv comb
-- statement:
--   The Tor Ref construction uses the is Tw Inv comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationGlueHolds.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationGlueHolds.lean#L16-L20

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMapHoldsStatement
import Definitions.hex_dd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRayEventuallyStatement
import Definitions.hex_fb.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsCoverModelsStatement
import Definitions.hex_cd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationOnCoverGluesStatement
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationCoverTwistedInvariantStatement
import Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationGlueHolds
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.isTwInv_comb {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {ψ φ : InvFun (𝓞 E)}
    (hψ : IsTwInv H ψ) (hφ : IsTwInv H φ) (x y : ℕ) : IsTwInv H (comb x ψ y φ) := by sorry
