-- Prove2me | Theorems.hex_79.hex_6c.Thm_PositivityTheory_ThKF_anAll_of
-- name    : PositivityTheory.ThKF.anAll_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:11:37.934381+00:00
-- url     : https://prove2.me/theorems/796ca371-9624-55ad-96d2-4e22c2e2b32b
-- title:
--   Th KF: an All of
-- statement:
--   The Th KF construction uses the an All of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsEnlarge.lean#L67-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsEnlarge.lean#L67-L117

import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Definitions.hex_6b.hex_97.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsEnlarge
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKF.anAll_of (hW : WeilConv) (hC : KCoinv) (hI : ILeft) : AnAll := by sorry
