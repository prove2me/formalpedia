-- Prove2me | Theorems.hex_80.hex_cc.Thm_Formalism_MainNotions_KernelEntryData_one_parity_tops_excluded_none
-- name    : Formalism.MainNotions.KernelEntryData.one_parity_tops_excluded_none
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:01:23.95221+00:00
-- url     : https://prove2.me/theorems/80cc437c-a7be-5c8c-8e5a-4502c0208587
-- title:
--   Kernel Entry Data: one parity tops excluded none
-- statement:
--   The Kernel Entry Data construction uses the one parity tops excluded none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L590-L601
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L590-L601

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.KernelEntryData.one_parity_tops_excluded_none : OneParityTopsNoExclusion := by sorry
