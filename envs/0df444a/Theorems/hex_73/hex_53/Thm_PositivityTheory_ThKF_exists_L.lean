-- Prove2me | Theorems.hex_73.hex_53.Thm_PositivityTheory_ThKF_exists_L
-- name    : PositivityTheory.ThKF.exists_L
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:59:53.541298+00:00
-- url     : https://prove2.me/theorems/7353afdb-6e32-52bd-a43c-498ff83f998a
-- title:
--   Th KF: exists L
-- statement:
--   The Th KF construction uses the exists L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ActsComp.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ActsComp.lean#L36-L47

import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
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
open scoped ComplexConjugate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem PositivityTheory.ThKF.exists_L (hp : IsPair B M χX χW om r s r' s') {𝓒} (hc : Cls B M om 𝓒) {ψ} (hψ : ψ ∈ SB (Fin n × Fin d → Af F))
    (h𝓒 : ∀ f : SInf F (Fin n × Fin d), pureA F f ψ ∈ 𝓒) :
    ∃ L : UA σ W.J → SInf F (Fin n × Fin d) →L[ℂ] ℂ, ∀ h f, L h f = M.I om (pureA F f ψ) h := by sorry
