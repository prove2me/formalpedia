-- Prove2me | Theorems.hex_8e.hex_77.Thm_Formalism_NG_globalColumn
-- name    : Formalism.NG.globalColumn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T10:16:57.577043+00:00
-- url     : https://prove2.me/theorems/8e776967-6f57-4638-bb5b-c9b26011721d
-- title:
--   NG: global Column
-- statement:
--   The NG construction uses the global Column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/GlobalColumn.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CharacterColumnKernels/IdempotentNormalForms/GlobalColumn.lean#L12-L20

import Definitions.hex_26.hex_eb.Def_Formalism_CharacterColumnKernels_StatementGC
import Definitions.hex_4a.hex_99.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GlobalModuleOf
import Definitions.hex_a2.hex_d8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CupKillAdm
import Definitions.hex_93.hex_4e.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GlobalConcreteOf
import Definitions.hex_18.hex_52.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_GlobalColumn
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

theorem Formalism.NG.globalColumn : StatGlobalColumn := by sorry
