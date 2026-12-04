-- Prove2me | Theorems.hex_cc.hex_05.Thm_PositivityTheory_ThKF_Cart_exists_point
-- name    : PositivityTheory.ThKF.Cart.exists_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:09.487099+00:00
-- url     : https://prove2.me/theorems/cc052167-2e6e-5d3d-b4a7-1f156a57c1f9
-- title:
--   Cart: exists point
-- statement:
--   The Cart construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L271-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L271-L300

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Cart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {β : Type} [Fintype β] [DecidableEq β]

theorem PositivityTheory.ThKF.Cart.exists_point {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (J : Matrix β β (AE F E))
    (g g' : InfinitePlace F → Matrix β β ℂ) (hi : ∀ w, g w * g' w = 1)
    (hu : ∀ w, (g w)ᵀ * J.map (piInf (τ w)) * (g w).map star = J.map (piInf (τ w))) :
    ∃ x : UG (cA σ) J, At (evI F) ((x.1 : Matrix β β (AE F E)) - 1) ∧ ∀ w, (x.1 : Matrix β β (AE F E)).map (piInf (τ w)) = g w := by sorry
