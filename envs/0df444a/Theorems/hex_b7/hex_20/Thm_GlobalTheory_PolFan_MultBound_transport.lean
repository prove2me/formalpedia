-- Prove2me | Theorems.hex_b7.hex_20.Thm_GlobalTheory_PolFan_MultBound_transport
-- name    : GlobalTheory.PolFan.MultBound.transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:31:10.527118+00:00
-- url     : https://prove2.me/theorems/b72054f3-1aef-5ce3-903a-86db435e4194
-- title:
--   Mult Bound: transport
-- statement:
--   The Mult Bound construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MaxSimplicialCellMultiplicityLtTopOfIsPolyFan.lean#L80-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MaxSimplicialCellMultiplicityLtTopOfIsPolyFan.lean#L80-L97

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_b4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitelyManyIsoClassesProjectiveNumberFieldStatement
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdConeStatement
import Definitions.hex_91.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorOnRayOfLinIndepSubcellStatement
import Definitions.hex_f1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFan
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_98.hex_7c.Thm_GlobalTheory_ArcTransport_transport
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_29.hex_05.Thm_GlobalTheory_OneBasis_ShortSum_transport
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_SecMove_transport
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.MultBound
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  {X₁ : Type} [AddCommGroup X₁] [Module O X₁] {m : ℕ}

theorem GlobalTheory.PolFan.MultBound.transport [Module.Finite O X] [Module.Finite O X₁] (e : X ≃ₗ[O] X₁) {δ : Fin m → LinearMap.BilinForm ℤ X₁}
    (h : IsCell bar φ δ) (hl : LinearIndependent ℤ δ) (hp : ∀ i, IsPrim bar (⟨δ i, h.mem i⟩ : balForms bar X₁)) :
    ∃ h' : IsCell bar φ (fun i => pull e.toLinearMap (δ i)), LinearIndependent ℤ (fun i => pull e.toLinearMap (δ i)) ∧
      (∀ i, IsPrim bar (⟨_, h'.mem i⟩ : balForms bar X)) ∧
      cellMult bar (fun i => (⟨pull e.toLinearMap (δ i), h'.mem i⟩ : balForms bar X)) =
        cellMult bar (fun i => (⟨δ i, h.mem i⟩ : balForms bar X₁)) := by sorry
