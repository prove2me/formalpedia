-- Prove2me | Theorems.hex_cc.hex_56.Thm_PI_LocFramePrimWork_DiffLoc_OEv
-- name    : PI.LocFramePrimWork.DiffLoc_OEv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:11:50.157255+00:00
-- url     : https://prove2.me/theorems/cc56b48c-60e6-4361-8ac8-4fe234db8c4f
-- title:
--   Loc Frame Prim Work: Diff Loc OEv
-- statement:
--   The Loc Frame Prim Work construction uses the Diff Loc OEv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/DiffLoc.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/DiffLoc.lean#L20-L26

import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_a5.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_DiffLoc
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
open scoped TensorProduct Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem PI.LocFramePrimWork.DiffLoc_OEv (p : Fv F v ⊗[F] E) : p ∈ OEv (E := E) v ↔ p ∈ DiffLoc_P (E := E) v := by sorry
