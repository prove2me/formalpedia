-- Prove2me | Theorems.hex_4e.hex_88.Thm_P2M_Formalism_IndefR_Eqv_measurableMul__GA_eadd0eceb1ac
-- name    : P2M_Formalism_IndefR_Eqv_measurableMul__GA_eadd0eceb1ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:55.087255+00:00
-- url     : https://prove2.me/theorems/4e883018-e894-57ab-8a11-d7740b953afb
-- title:
--   P2 M Formalism Indef R Eqv measurable Mul  GA eadd0eceb1ac: P2 M Formalism Indef R Eqv measurable Mul  GA eadd0eceb1ac
-- statement:
--   The P2 M Formalism Indef R Eqv measurable Mul  GA eadd0eceb1ac construction uses the P2 M Formalism Indef R Eqv measurable Mul  GA eadd0eceb1ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GinfCSecondCountable.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GinfCSecondCountable.lean#L34-L36

import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_db.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_HfinExistsMat
import Definitions.hex_c6.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FdomExistsAll
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_IndefR_Eqv_measurableMul__GA_eadd0eceb1ac (V : HSp D) : MeasurableMul₂ (GA D V) := by sorry

alias «Formalism».«IndefR».«Eqv».«measurableMul₂_GA» := P2M_Formalism_IndefR_Eqv_measurableMul__GA_eadd0eceb1ac
