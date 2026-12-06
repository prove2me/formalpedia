-- Prove2me | Theorems.hex_6c.hex_2c.Thm_P2M_PositivityTheory_ThKG_Loc_I_right__a7a14bc25df2
-- name    : P2M_PositivityTheory_ThKG_Loc_I_right__a7a14bc25df2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:28:46.292159+00:00
-- url     : https://prove2.me/theorems/6c2c659c-690d-593b-8d07-f9628f86342b
-- title:
--   P2 M Positivity Theory Th KG Loc I right  a7a14bc25df2: P2 M Positivity Theory Th KG Loc I right  a7a14bc25df2
-- statement:
--   The P2 M Positivity Theory Th KG Loc I right  a7a14bc25df2 construction uses the P2 M Positivity Theory Th KG Loc I right  a7a14bc25df2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ISmulEqZero.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ISmulEqZero.lean#L69-L71

import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}

theorem P2M_PositivityTheory_ThKG_Loc_I_right__a7a14bc25df2 (M : Model σ X W) (om : Rep σ X W) (Φ : Fn F n d) (h₀ h : UA σ W.J) :
    M.I om (om (1, h₀) Φ) h = M.I om Φ (h * h₀) := by sorry

alias «PositivityTheory».«ThKG».«Loc».«I_right'» := P2M_PositivityTheory_ThKG_Loc_I_right__a7a14bc25df2
