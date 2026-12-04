-- Prove2me | Theorems.hex_92.hex_58.Thm_PositivityTheory_ThKG_alg_A
-- name    : PositivityTheory.ThKG.alg_A
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:52.962638+00:00
-- url     : https://prove2.me/theorems/92582937-de18-52bc-91c3-5d88ba84606e
-- title:
--   Th KG: alg A
-- statement:
--   The Th KG construction uses the alg A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/KeyAOf.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/KeyAOf.lean#L17-L18

import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)

theorem PositivityTheory.ThKG.alg_A {C₀ C₁ C₂ s l y c : ℂ} (h : C₀ ≠ 0) : C₁ * (c * (C₂ * s * l * y)) = C₂ * C₁ / C₀ * s * l * c * (C₀ * y) := by sorry
