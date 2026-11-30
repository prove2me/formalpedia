-- Prove2me | Theorems.hex_c1.hex_67.Thm_PI_NGStepBBW_isOpen_R_split
-- name    : PI.NGStepBBW.isOpen_R_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:51.770445+00:00
-- url     : https://prove2.me/theorems/c1672d87-80da-5ba1-855c-1012c16adb7f
-- title:
--   NGStep BBW: is Open R split
-- statement:
--   The NGStep BBW construction uses the is Open R split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L123-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L123-L141

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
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
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem PI.NGStepBBW.isOpen_R_split [IsNonarchimedeanLocalField F] {M : Model F E} {g : SplitG M.L}
    (h : M.split = some g) : IsOpen (M.R : Set E) := by sorry
