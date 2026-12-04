-- Prove2me | Theorems.hex_72.hex_8c.Thm_Formalism_IndefR_ModelConjugation_modelConjAt_rec
-- name    : Formalism.IndefR.ModelConjugation.modelConjAt_rec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:43.55558+00:00
-- url     : https://prove2.me/theorems/728c229f-6917-51f1-aa77-a6e3d8aaccbc
-- title:
--   Model Conjugation: model Conj At rec
-- statement:
--   The Model Conjugation construction uses the model Conj At rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L193-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L193-L206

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
variable {D : D7}
variable {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.ModelConjugation.modelConjAt_rec (D : D7) (hN : D.NodeGap (4 * (D.R.N D.R.m : ℝ) ^ 3 + 2 * D.R.t + 6))
    (M : DSModel (D.sp.Y 0) (parB (tparRec D) 0)) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) :
    ∀ v, ModelConjAt X M v (X.pl v) (Afr X M v) (Afr' X M v) := by sorry
