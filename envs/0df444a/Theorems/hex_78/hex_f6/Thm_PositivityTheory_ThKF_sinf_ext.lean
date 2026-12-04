-- Prove2me | Theorems.hex_78.hex_f6.Thm_PositivityTheory_ThKF_sinf_ext
-- name    : PositivityTheory.ThKF.sinf_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:59:42.582003+00:00
-- url     : https://prove2.me/theorems/78f67957-5999-5011-969f-9b5e9194acad
-- title:
--   Th KF: sinf ext
-- statement:
--   The Th KF construction uses the sinf ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ActsComp.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ActsComp.lean#L31-L34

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

theorem PositivityTheory.ThKF.sinf_ext {κ : Type} [Fintype κ] {f g : SInf F κ} (h : ∀ L : SInf F κ →L[ℂ] ℂ, L f = L g) : f = g := by sorry
