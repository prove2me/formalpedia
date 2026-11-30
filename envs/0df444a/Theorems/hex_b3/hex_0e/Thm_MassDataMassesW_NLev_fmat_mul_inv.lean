-- Prove2me | Theorems.hex_b3.hex_0e.Thm_MassDataMassesW_NLev_fmat_mul_inv
-- name    : MassDataMassesW.NLev.fmat_mul_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:30.442323+00:00
-- url     : https://prove2.me/theorems/b30e2e35-765a-549d-ac5b-2d5af64056d2
-- title:
--   NLev: fmat mul inv
-- statement:
--   The NLev construction uses the fmat mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FmatInvMul.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FmatInvMul.lean#L36-L37

import Mathlib
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Definitions.hex_47.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FmatInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MassDataMassesW MassDataMassesW.NLev
variable {I : AutInst}

theorem MassDataMassesW.NLev.fmat_mul_inv (x : I.Gf) : I.fmat x * I.fmat x⁻¹ = 1 := by sorry
