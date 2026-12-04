-- Prove2me | Theorems.hex_75.hex_31.Thm_Formalism_IndefR_ModelConjugation_model_hc_gap
-- name    : Formalism.IndefR.ModelConjugation.model_hc_gap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:43.534866+00:00
-- url     : https://prove2.me/theorems/7531c922-b431-5838-bab5-9d22ff8f8b72
-- title:
--   Model Conjugation: model hc gap
-- statement:
--   The Model Conjugation construction uses the model hc gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L115-L120

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.ModelConjugation.model_hc_gap (D : D7) (h : ℝ) (hN : D.NodeGap h) (M : DSModel (D.sp.Y 0) (parB (tparRec D) 0))
    (τ : D.what₂.Tau) : Formalism.QuantumDeterminants.IsHCParam (M.lam τ) ∧ Formalism.QuantumDeterminants.GapAtLeast (M.ε τ) (M.lam τ) h := by sorry
