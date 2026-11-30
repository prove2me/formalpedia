-- Prove2me | Theorems.hex_56.hex_9b.Thm_PI_InSClassConstW_e_eq
-- name    : PI.InSClassConstW.e_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:58:58.067024+00:00
-- url     : https://prove2.me/theorems/569b4419-061f-4008-9464-bf3b40c42841
-- title:
--   In SClass Const W: e eq
-- statement:
--   The In SClass Const W construction uses the e eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagClassConstancy/FlagOfInSFRight.lean#L102-L106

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

theorem PI.InSClassConstW.e_eq {T' : E} {x y : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
    (hfr : ∀ a, frame y a = n (m (frame x a))) (a : Fin r) : y.fl.e a = n (m (x.fl.e a)) := by sorry
