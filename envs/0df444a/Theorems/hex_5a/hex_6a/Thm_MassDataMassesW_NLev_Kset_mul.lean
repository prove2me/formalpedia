-- Prove2me | Theorems.hex_5a.hex_6a.Thm_MassDataMassesW_NLev_Kset_mul
-- name    : MassDataMassesW.NLev.Kset_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:35.35929+00:00
-- url     : https://prove2.me/theorems/5a6a02d4-47a8-570b-b8ed-325a2ca85d37
-- title:
--   NLev: Kset mul
-- statement:
--   The NLev construction uses the Kset mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FmatInvMul.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/FmatInvMul.lean#L28-L31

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

theorem MassDataMassesW.NLev.Kset_mul {x y : I.Gf} (hx : x ∈ I.Kset) (hy : y ∈ I.Kset) : x * y ∈ I.Kset := by sorry
