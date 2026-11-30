-- Prove2me | Theorems.hex_ad.hex_8d.Thm_PI_ScPiBuildW_Asm_inner_of_norm
-- name    : PI.ScPiBuildW.Asm.inner_of_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:38:22.873968+00:00
-- url     : https://prove2.me/theorems/ad8db9ab-da50-4b66-81a8-832f9ee86a71
-- title:
--   Asm: inner of norm
-- statement:
--   The Asm construction uses the inner of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/InnerOfNorm.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/InnerOfNorm.lean#L16-L18

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_PeriodIntegrals_ScPiExists
import Definitions.hex_03.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_LocalFramePreservesOrthogonal
import Definitions.hex_24.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_LocFrame
import Definitions.hex_9c.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_ContinuousOnTensOp
import Definitions.hex_f9.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_InnerOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped InnerProductSpace
open PI PI.ScPiBuildW PI.ScPiBuildW.Asm
open PI.ScPiExists Formalism.MainNotions.S

theorem PI.ScPiBuildW.Asm.inner_of_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    (hT : ∀ v, ‖T v‖ = ‖v‖) (u w : H) : ⟪T u, T w⟫_ℂ = ⟪u, w⟫_ℂ := by sorry
