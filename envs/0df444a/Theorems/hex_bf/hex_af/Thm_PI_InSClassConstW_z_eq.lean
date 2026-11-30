-- Prove2me | Theorems.hex_bf.hex_af.Thm_PI_InSClassConstW_z_eq
-- name    : PI.InSClassConstW.z_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:26:30.18106+00:00
-- url     : https://prove2.me/theorems/bfaf07c7-a0d0-4fcd-ad63-d12775299a6e
-- title:
--   In SClass Const W: z eq
-- statement:
--   The In SClass Const W construction uses the z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L108-L112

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

theorem PI.InSClassConstW.z_eq {T' : E} {x y : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
    (hfr : ∀ a, frame y a = n (m (frame x a))) : y.fl.z = n (m x.fl.z) := by sorry
