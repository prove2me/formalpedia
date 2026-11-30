-- Prove2me | Theorems.hex_d8.hex_b1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_absV_mul
-- name    : PI.UnitaryGroupMassFormula.LocJacTyp.absV_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T01:16:58.3478+00:00
-- url     : https://prove2.me/theorems/d8b1ad8c-7d05-49ee-a695-369f5a1a0e98
-- title:
--   Loc Jac Typ: abs V mul
-- statement:
--   The Loc Jac Typ construction uses the abs V mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/KitAbs.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalJacobianType/KitAbs.lean#L30-L42

import Mathlib
import Definitions.hex_c5.hex_db.Def_Formalism_PeriodIntegrals_LocJacTyp
import Definitions.hex_40.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_KitAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain PI.LocJacTyp
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem PI.UnitaryGroupMassFormula.LocJacTyp.absV_mul (x y : Fv F v) : absV v (x * y) = absV v x * absV v y := by sorry
