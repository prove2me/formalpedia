-- Prove2me | Theorems.hex_84.hex_71.Thm_Formalism_MainNotions_KernelEntryData_Nprime_zero
-- name    : Formalism.MainNotions.KernelEntryData.Nprime_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:04.176386+00:00
-- url     : https://prove2.me/theorems/8471044a-a5a9-5d2c-9a84-0d4d46bfd8ad
-- title:
--   Kernel Entry Data: Nprime zero
-- statement:
--   The Kernel Entry Data construction uses the Nprime zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L661-L664
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L661-L664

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

theorem Formalism.MainNotions.KernelEntryData.Nprime_zero {n' k1 : ℕ} (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (j : ℕ) :
    FormalGroupSystem.Nprime lam0 w j 0 = 0 := by sorry
