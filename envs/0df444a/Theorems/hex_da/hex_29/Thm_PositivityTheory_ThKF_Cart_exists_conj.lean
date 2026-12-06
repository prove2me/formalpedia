-- Prove2me | Theorems.hex_da.hex_29.Thm_PositivityTheory_ThKF_Cart_exists_conj
-- name    : PositivityTheory.ThKF.Cart.exists_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:46:24.206308+00:00
-- url     : https://prove2.me/theorems/da29fae3-d87e-5259-be5a-16a03e500ae6
-- title:
--   Cart: exists conj
-- statement:
--   The Cart construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L311-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CartanA.lean#L311-L321

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj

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

theorem PositivityTheory.ThKF.Cart.exists_conj {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {m r s : ℕ} (Y : Spc F E m)
    (c : ℂ) (hc : c ≠ 0) (θ₂ : InfinitePlace F → Matrix (Fin m) (Fin m) ℂ) (hs : ∀ w, HasSig (c • Y.J.map (τ w).1) r s)
    (h1 : ∀ w, IsCartan (c • Y.J.map (τ w).1) (Y.θ w)) (h2 : ∀ w, IsCartan (c • Y.J.map (τ w).1) (θ₂ w)) :
    ∃ h ∈ UAt σ Y (evI F), ∀ w, (mat h).map (piInf (τ w)) * θ₂ w = Y.θ w * (mat h).map (piInf (τ w)) := by sorry
