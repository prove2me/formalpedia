-- Prove2me | Theorems.hex_8d.hex_75.Thm_Formalism_L2_KerInert_admissible_all_levels
-- name    : Formalism.L2.KerInert.admissible_all_levels
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:35:50.907594+00:00
-- url     : https://prove2.me/theorems/8d75f40a-96de-5c62-b57d-0a0cb59448ab
-- title:
--   Ker Inert: admissible all levels
-- statement:
--   The Ker Inert construction uses the admissible all levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/AdmissibleAllLevels.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/AdmissibleAllLevels.lean#L9-L10

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_9a.hex_f2.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleAllLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert

theorem Formalism.L2.KerInert.admissible_all_levels : Adm8All := by sorry
