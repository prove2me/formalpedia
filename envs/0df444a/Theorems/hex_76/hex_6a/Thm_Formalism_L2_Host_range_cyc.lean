-- Prove2me | Theorems.hex_76.hex_6a.Thm_Formalism_L2_Host_range_cyc
-- name    : Formalism.L2.Host.range_cyc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:06:46.804388+00:00
-- url     : https://prove2.me/theorems/766a058e-8ebd-5f06-8870-ce34ee8aca18
-- title:
--   Host: range cyc
-- statement:
--   The Host construction uses the range cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/ExistsCycAct.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/ExistsCycAct.lean#L13-L15

import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
import Definitions.hex_60.hex_89.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostRam
import Definitions.hex_d8.hex_ad.Def_Formalism_LocalToGlobal_UnitaryNorms_ExistsCycAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IntermediateField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.L2.Host.range_cyc (M : ℕ) [NeZero M] (κ : CyclotomicField M ℚ →ₐ[ℚ] Qb) : κ.fieldRange = cycQ M := by sorry
