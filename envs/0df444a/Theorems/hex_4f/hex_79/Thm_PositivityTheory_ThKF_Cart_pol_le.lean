-- Prove2me | Theorems.hex_4f.hex_79.Thm_PositivityTheory_ThKF_Cart_pol_le
-- name    : PositivityTheory.ThKF.Cart.pol_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:35.848484+00:00
-- url     : https://prove2.me/theorems/4f7909a6-d515-521b-9d8c-11e119587c8d
-- title:
--   Cart: pol le
-- statement:
--   The Cart construction uses the pol le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Cartan.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/Cartan.lean#L26-L52

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_db.hex_9a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Cartan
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
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.RealLift
open PositivityTheory.ThKF.Cart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem PositivityTheory.ThKF.Cart.pol_le {X X₂ : Spc F E n} {W W₂ : Spc F E d} (M : Model σ X W) (M₂ : Model σ X₂ W₂) (ψ : AddChar (AF F) ℂ)
    (τ : ∀ w : InfinitePlace F, EmbOver E w) (D : Matrix (Fin n) (Fin d) (AE F E) → SInf F (Fin n × Fin d) → SInf F (Fin n × Fin d))
    (hD : ∀ u, At (evI F) u → ∀ f f₁ : SInf F (Fin n × Fin d), ActsD (evI F) (M.heisLine ψ u) f f₁ ↔ f₁ = D u f)
    (hD₂ : ∀ u, At (evI F) u → ∀ f f₁ : SInf F (Fin n × Fin d), ActsD (evI F) (M₂.heisLine ψ u) f f₁ ↔ f₁ = D u f)
    (T : SInf F (Fin n × Fin d) →ₗ[ℂ] SInf F (Fin n × Fin d)) (a : Matrix (Fin n) (Fin n) (AE F E))
    (b : Matrix (Fin d) (Fin d) (AE F E)) (hT : ∀ u, At (evI F) u → ∀ f, T (D (a * u * bᵀ) f) = D u (T f))
    (hsurj : ∀ u, At (evI F) u → ∃ u₀ : Matrix (Fin n) (Fin d) (AE F E), At (evI F) u₀ ∧ a * u₀ * bᵀ = u)
    (ha : ∀ w, a.map (piInf (τ w)) * X.θ w = X₂.θ w * a.map (piInf (τ w)))
    (hb : ∀ w, b.map (piInf (τ w)) * W.θ w = W₂.θ w * b.map (piInf (τ w))) :
    (M₂.Pol ψ τ).map T ≤ M.Pol ψ τ := by sorry
