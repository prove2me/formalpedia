-- Prove2me | Theorems.hex_4f.hex_59.Thm_PositivityTheory_ThKW_RealC_tmul_split
-- name    : PositivityTheory.ThKW.RealC.tmul_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:25.212353+00:00
-- url     : https://prove2.me/theorems/4f5921cd-fa9a-5802-b70e-e8f1c582a176
-- title:
--   Real C: tmul split
-- statement:
--   The Real C construction uses the tmul split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousTheta.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/ContinuousTheta.lean#L12-L14

import Mathlib
import Definitions.hex_ee.hex_49.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsBis
import Definitions.hex_0c.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.RealC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKW.RealC.tmul_split {R : Type} [CommRing R] [Algebra F R] (a : R) (x : E) :
    a ⊗ₜ[F] x = (a ⊗ₜ[F] (1 : E)) * ((1 : R) ⊗ₜ[F] x) := by sorry
