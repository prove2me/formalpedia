-- Prove2me | Theorems.hex_6a.hex_14.Thm_PI_LocFramePrimWork_primitiveOfDualFunctionals
-- name    : PI.LocFramePrimWork.primitiveOfDualFunctionals
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:13:21.492809+00:00
-- url     : https://prove2.me/theorems/6a149b1d-3581-4896-9973-009e6267a597
-- title:
--   Loc Frame Prim Work: primitive Of Dual Functionals
-- statement:
--   The Loc Frame Prim Work construction uses the primitive Of Dual Functionals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/Assemble.lean#L99-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/Assemble.lean#L99-L208

import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_c4.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocFramePrimWork
open NumberField IsDedekindDomain PI.LocFramePrim
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}

theorem PI.LocFramePrimWork.primitiveOfDualFunctionals : Assemble := by sorry
