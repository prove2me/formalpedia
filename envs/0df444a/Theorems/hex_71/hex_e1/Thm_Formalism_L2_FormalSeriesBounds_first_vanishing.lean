-- Prove2me | Theorems.hex_71.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_first_vanishing
-- name    : Formalism.L2.FormalSeriesBounds.first_vanishing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:30:27.629129+00:00
-- url     : https://prove2.me/theorems/71e1c958-950b-55b0-8b0d-77ca74837da4
-- title:
--   Formal Series Bounds: first vanishing
-- statement:
--   The Formal Series Bounds construction uses the first vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffLMulCvFrob.lean#L328-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffLMulCvFrob.lean#L328-L333

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.first_vanishing : GoodVectorsMulPrimePowerCoefficientsVanish := by sorry
