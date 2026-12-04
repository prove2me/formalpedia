-- Prove2me | Theorems.hex_91.hex_62.Thm_PositivityTheory_ThKF_detW
-- name    : PositivityTheory.ThKF.detW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:47:50.145832+00:00
-- url     : https://prove2.me/theorems/9162f87e-5cf5-560a-8f67-9cc168324176
-- title:
--   Th KF: det W
-- statement:
--   The Th KF construction uses the det W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsBeta.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsBeta.lean#L124-L128

import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
import Definitions.hex_95.hex_79.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_AdmDef
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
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
variable {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem PositivityTheory.ThKF.detW (hp : IsPair B M χX χW om r s r' s') : W.J.det ≠ 0 := by sorry
