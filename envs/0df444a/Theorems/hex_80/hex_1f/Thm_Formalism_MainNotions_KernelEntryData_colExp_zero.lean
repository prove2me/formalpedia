-- Prove2me | Theorems.hex_80.hex_1f.Thm_Formalism_MainNotions_KernelEntryData_colExp_zero
-- name    : Formalism.MainNotions.KernelEntryData.colExp_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:04.731952+00:00
-- url     : https://prove2.me/theorems/801f44b8-5192-5717-985d-4813e5a27d78
-- title:
--   Kernel Entry Data: col Exp zero
-- statement:
--   The Kernel Entry Data construction uses the col Exp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L651-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L651-L654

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

theorem Formalism.MainNotions.KernelEntryData.colExp_zero (j : ℕ) (I : X.ColCh j) (v : X.Pl) (s : Fin (X.G.P.n' v)) (c : ℕ) :
    X.colExp j I (fun _ => 0) v s c = 0 := by sorry
