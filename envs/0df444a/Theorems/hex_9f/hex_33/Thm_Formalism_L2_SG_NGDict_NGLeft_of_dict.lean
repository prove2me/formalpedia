-- Prove2me | Theorems.hex_9f.hex_33.Thm_Formalism_L2_SG_NGDict_NGLeft_of_dict
-- name    : Formalism.L2.SG.NGDict.NGLeft_of_dict
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:40.515153+00:00
-- url     : https://prove2.me/theorems/9f33f5b2-0b55-531b-8c20-6d872f83b79e
-- title:
--   NGDict: NGLeft of dict
-- statement:
--   The NGDict construction uses the NGLeft of dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/NGDict.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/NGDict.lean#L156-L160

import Mathlib
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_06.hex_34.Def_Formalism_FlagUnipotentLattices_GlobalAssemblyDoubled
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGDict
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints

theorem Formalism.L2.SG.NGDict.NGLeft_of_dict (k r : ℕ) (hk : 4 * r + 7 ≤ k) (hG : Glue k r) (hD : DictAll k r) : NGLeft k r 22 7 := by sorry
