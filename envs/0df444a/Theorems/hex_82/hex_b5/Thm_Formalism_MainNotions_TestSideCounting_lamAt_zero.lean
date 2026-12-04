-- Prove2me | Theorems.hex_82.hex_b5.Thm_Formalism_MainNotions_TestSideCounting_lamAt_zero
-- name    : Formalism.MainNotions.TestSideCounting.lamAt_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:34:27.225769+00:00
-- url     : https://prove2.me/theorems/82b51ed3-78a2-570a-9d79-3c69b948c874
-- title:
--   Test Side Counting: lam At zero
-- statement:
--   The Test Side Counting construction uses the lam At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneMemH0WeightZero.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneMemH0WeightZero.lean#L19-L25

import Definitions.hex_13.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FilterOfSupported
import Definitions.hex_20.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4
import Definitions.hex_b3.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneMemH0WeightZero
import Theorems.hex_ba.hex_3a.Thm_Formalism_MainNotions_G_LatticeSystems_H0_le_twisted_nabla
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (kp_lamAt_antitone H0_le_twisted_nabla)

theorem Formalism.MainNotions.TestSideCounting.lamAt_zero {n' m : ℕ} {X : Fin n' → Fin (m + 1) → ℤ} {s : Fin n'} (h : X s = 0) : lamAt X s = 0 := by sorry
