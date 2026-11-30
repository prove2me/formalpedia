-- Prove2me | Theorems.hex_5d.hex_9d.Thm_Formalism_NG_globalConcrete
-- name    : Formalism.NG.globalConcrete
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:56:03.530793+00:00
-- url     : https://prove2.me/theorems/5d9db5ab-128f-4c13-b37d-0a0b85f51c4a
-- title:
--   NG: global Concrete
-- statement:
--   The NG construction uses the global Concrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/GlobalConcreteOf.lean#L168-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/GlobalConcreteOf.lean#L168-L168

import Definitions.hex_c0.hex_e3.Def_Formalism_CharacterColumnKernels_StatementN
import Definitions.hex_85.hex_7a.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GenFin
import Definitions.hex_56.hex_24.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_DetTri
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_b4.hex_ab.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SingleEqSmul
import Definitions.hex_c5.hex_93.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_VccSpan
import Definitions.hex_93.hex_4e.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GlobalConcreteOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.NG
universe u v w

theorem Formalism.NG.globalConcrete : CharacterColumnGlobal := by sorry
