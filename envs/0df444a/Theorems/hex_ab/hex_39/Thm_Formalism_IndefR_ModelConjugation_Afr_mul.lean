-- Prove2me | Theorems.hex_ab.hex_39.Thm_Formalism_IndefR_ModelConjugation_Afr_mul
-- name    : Formalism.IndefR.ModelConjugation.Afr_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:30.331455+00:00
-- url     : https://prove2.me/theorems/ab39e5cb-87c5-568a-b807-840c559fd2de
-- title:
--   Model Conjugation: Afr mul
-- statement:
--   The Model Conjugation construction uses the Afr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L162-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L162-L170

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

theorem Formalism.IndefR.ModelConjugation.Afr_mul (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (M : DSModel (D.sp.Y 0) S)
    (v : NumberField.InfinitePlace X.B.I.F) : Afr X M v * Afr' X M v = 1 := by sorry
