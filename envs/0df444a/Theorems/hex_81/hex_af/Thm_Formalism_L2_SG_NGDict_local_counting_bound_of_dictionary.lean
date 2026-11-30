-- Prove2me | Theorems.hex_81.hex_af.Thm_Formalism_L2_SG_NGDict_local_counting_bound_of_dictionary
-- name    : Formalism.L2.SG.NGDict.local_counting_bound_of_dictionary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:47:37.753139+00:00
-- url     : https://prove2.me/theorems/81afed53-c4cc-5216-98e4-fcffff88b2e3
-- title:
--   NGDict: local counting bound of dictionary
-- statement:
--   The NGDict construction uses the local counting bound of dictionary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/NGDict.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/NGDict.lean#L162-L164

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

theorem Formalism.L2.SG.NGDict.local_counting_bound_of_dictionary (k r : ℕ) (C : ℝ) (hk : 4 * r + 7 ≤ k) (hC1 : (gainBoundConstant 22 7 : ℝ) ≤ C) (hC2 : (nongenericConstantNoGain 22 : ℝ) ≤ C)
    (hG : Glue k r) (hD : DictAll k r) : Formalism.MainNotions.NonGenericAndKTwoTheorems.NonGenericLocalBound k r C := by sorry
