-- Prove2me | Theorems.hex_ab.hex_87.Thm_Formalism_MainNotions_KernelEntryData_al_eq
-- name    : Formalism.MainNotions.KernelEntryData.al_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:58:22.590914+00:00
-- url     : https://prove2.me/theorems/ab8783cb-5468-4932-abdd-cbecbe915108
-- title:
--   Kernel Entry Data: al eq
-- statement:
--   The Kernel Entry Data construction uses the al eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L633-L639
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/KernelEntryData.lean#L633-L639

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

theorem Formalism.MainNotions.KernelEntryData.al_eq {n' k1 : ℕ} (t j : ℕ) (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ)
    (hk : 1 ≤ k1) (s : Fin n') : al TT (fun s i => FormalGroupSystem.nu t lam0 w j s i) s = FormalGroupSystem.al TT lam0 s := by sorry
