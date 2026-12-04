-- Prove2me | Theorems.hex_c2.hex_74.Thm_P2M_Formalism_IndefR_ModelConjugation_Afr__mul_4579e5b4283c
-- name    : P2M_Formalism_IndefR_ModelConjugation_Afr__mul_4579e5b4283c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:39.664482+00:00
-- url     : https://prove2.me/theorems/c274f61c-4394-5ac2-9587-87d7f6143d74
-- title:
--   P2 M Formalism Indef R Model Conjugation Afr  mul 4579e5b4283c: P2 M Formalism Indef R Model Conjugation Afr  mul 4579e5b4283c
-- statement:
--   The P2 M Formalism Indef R Model Conjugation Afr  mul 4579e5b4283c construction uses the P2 M Formalism Indef R Model Conjugation Afr  mul 4579e5b4283c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L172-L180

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

theorem P2M_Formalism_IndefR_ModelConjugation_Afr__mul_4579e5b4283c (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (M : DSModel (D.sp.Y 0) S)
    (v : NumberField.InfinitePlace X.B.I.F) : Afr' X M v * Afr X M v = 1 := by sorry

alias «Formalism».«IndefR».«ModelConjugation».«Afr'_mul» := P2M_Formalism_IndefR_ModelConjugation_Afr__mul_4579e5b4283c
