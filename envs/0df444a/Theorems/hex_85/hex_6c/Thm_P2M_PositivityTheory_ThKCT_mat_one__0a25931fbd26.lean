-- Prove2me | Theorems.hex_85.hex_6c.Thm_P2M_PositivityTheory_ThKCT_mat_one__0a25931fbd26
-- name    : P2M_PositivityTheory_ThKCT_mat_one__0a25931fbd26
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:43.560149+00:00
-- url     : https://prove2.me/theorems/856c8213-e794-5f33-8239-1d3e0c421c64
-- title:
--   P2 M Positivity Theory Th KCT mat one  0a25931fbd26: P2 M Positivity Theory Th KCT mat one  0a25931fbd26
-- statement:
--   The P2 M Positivity Theory Th KCT mat one  0a25931fbd26 construction uses the P2 M Positivity Theory Th KCT mat one  0a25931fbd26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/ConeBasic.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/ConeBasic.lean#L24-L24

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_a8.hex_71.Def_Development_WeilBound_ThetaLifts_SmallCones_HodgeTateFromSandwich
import Definitions.hex_48.hex_66.Def_Development_WeilBound_ThetaLifts_SmallCones_ConeBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E} {M : Model σ X W}
  {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem P2M_PositivityTheory_ThKCT_mat_one__0a25931fbd26 {J : Matrix (Fin n) (Fin n) E} : mat (1 : UA σ J) = 1 := by sorry

alias «PositivityTheory».«ThKCT».«mat_one'» := P2M_PositivityTheory_ThKCT_mat_one__0a25931fbd26
