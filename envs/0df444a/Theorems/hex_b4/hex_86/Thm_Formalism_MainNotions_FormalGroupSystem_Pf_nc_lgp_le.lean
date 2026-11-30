-- Prove2me | Theorems.hex_b4.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_lgp_le
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_lgp_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:41:48.910983+00:00
-- url     : https://prove2.me/theorems/b486d334-c19f-5a92-8b3a-718f6d0f352e
-- title:
--   Pf: nc lgp le
-- statement:
--   The Pf construction uses the nc lgp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcLgpLe.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcLgpLe.lean#L9-L27

import Definitions.hex_4d.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NumericalClosedOfNeed
import Definitions.hex_9f.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcLgpLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_lgp_le (p : ℕ) (hp : 2 ≤ p) (x : ℤ) (A : ℝ) (c : ℕ) (_hA : 1 ≤ A) (hx : (x : ℝ) ≤ A ^ c)
    (hl : 1 ≤ Real.logb p A) : (lgp p x : ℝ) ≤ (c + 1) * Real.logb p A := by sorry
