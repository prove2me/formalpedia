-- Prove2me | Theorems.hex_4c.hex_60.Thm_PositivityTheory_ThKF_pure_so
-- name    : PositivityTheory.ThKF.pure_so
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:36.094245+00:00
-- url     : https://prove2.me/theorems/4c60b699-0c58-5bde-9b26-7695130327e0
-- title:
--   Th KF: pure so
-- statement:
--   The Th KF construction uses the pure so property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L198-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/CuspidalClassOfWeilConvergence.lean#L198-L213

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_58.hex_d2.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv
import Definitions.hex_16.hex_4f.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CuspidalClassOfWeilConvergence
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem PositivityTheory.ThKF.pure_so (hp : IsPair B M χX χW om r s r' s') (f : SInf F (Fin n × Fin d)) {φ} (h1 : ∀ v, φ v ∈ SB _)
    (h2 : ∀ᶠ v in cofinite, φ v = M.vac v) {x} (hx : x ∈ Submodule.span ℂ (M.SoLoc B.ψ B.τ₁)) :
    pure f (Function.update φ B.v₁ x) ∈ M.So B.ψ B.τ₁ := by sorry
