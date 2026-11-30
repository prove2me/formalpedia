-- Prove2me | Theorems.hex_58.hex_f2.Thm_Formalism_MainNotions_KernelEntryData_PI_X
-- name    : Formalism.MainNotions.KernelEntryData.PI_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:05.464133+00:00
-- url     : https://prove2.me/theorems/58f2ca3f-96c2-5f27-bcdf-eee360066d9b
-- title:
--   Kernel Entry Data: PI X
-- statement:
--   The Kernel Entry Data construction uses the PI X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L656-L659
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L656-L659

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
variable {p : ℕ} [Fact p.Prime] (X : FormalGroupSystem.Sys p)

theorem Formalism.MainNotions.KernelEntryData.PI_X (j : ℕ) (I : X.ColCh j) : X.PI j I (fun _ => 0) = (shX X j).PI (rbX X j) (nuX X j) I := by sorry
