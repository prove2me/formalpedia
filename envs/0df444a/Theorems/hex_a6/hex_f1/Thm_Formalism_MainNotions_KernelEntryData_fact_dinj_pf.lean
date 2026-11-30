-- Prove2me | Theorems.hex_a6.hex_f1.Thm_Formalism_MainNotions_KernelEntryData_fact_dinj_pf
-- name    : Formalism.MainNotions.KernelEntryData.fact_dinj_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:42.798134+00:00
-- url     : https://prove2.me/theorems/a6f1ddd9-e25b-5863-98a4-be494b2bf80a
-- title:
--   Kernel Entry Data: fact dinj pf
-- statement:
--   The Kernel Entry Data construction uses the fact dinj pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L608-L631
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L608-L631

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

theorem Formalism.MainNotions.KernelEntryData.fact_dinj_pf : fact_dinj := by sorry
