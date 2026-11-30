-- Prove2me | Theorems.hex_ad.hex_a1.Thm_PI_InSClassConstW_Xsp_eq_of_flag
-- name    : PI.InSClassConstW.Xsp_eq_of_flag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:42:39.555701+00:00
-- url     : https://prove2.me/theorems/ada112b3-0f8c-5e12-a58b-6eb2d3af48c8
-- title:
--   In SClass Const W: Xsp eq of flag
-- statement:
--   The In SClass Const W construction uses the Xsp eq of flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L52-L55

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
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
open PI PI.InSClassConstW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.InSClassConstW.Xsp_eq_of_flag {T T' : E} {F : LFlag S r T} {G : LFlag S r T'} (h : ∀ j, Xflag G j = Xflag F j) :
    Xsp G = Xsp F := by sorry
