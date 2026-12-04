-- Prove2me | Theorems.hex_59.hex_89.Thm_Formalism_IndefR_ModelConjugation_rank_zeroth_component_eq
-- name    : Formalism.IndefR.ModelConjugation.rank_zeroth_component_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:56:13.13415+00:00
-- url     : https://prove2.me/theorems/59897c02-754d-5fff-a1c2-dbc58bf52ff1
-- title:
--   Model Conjugation: rank zeroth component eq
-- statement:
--   The Model Conjugation construction uses the rank zeroth component eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L54-L55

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

theorem Formalism.IndefR.ModelConjugation.rank_zeroth_component_eq (D : D7) : (D.sp.Y 0).rank = D.R.r := by sorry
