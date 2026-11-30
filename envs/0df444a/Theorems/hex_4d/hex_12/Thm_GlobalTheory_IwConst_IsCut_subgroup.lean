-- Prove2me | Theorems.hex_4d.hex_12.Thm_GlobalTheory_IwConst_IsCut_subgroup
-- name    : GlobalTheory.IwConst.IsCut.subgroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:53:49.557016+00:00
-- url     : https://prove2.me/theorems/4d128cdd-8035-5384-96e2-06f12ec86854
-- title:
--   Is Cut: subgroup
-- statement:
--   The Is Cut construction uses the subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L333-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetHsBall.lean#L333-L336

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}

theorem GlobalTheory.IwConst.IsCut.subgroup {ε : Fin n → Bool} {S : Set (Formalism.REAL.UJ ε)} {E : Fin d → Matrix (Fin n) (Fin n) ℂ}
    (h : IsCut ε S E) : ∃ H : Subgroup (Formalism.REAL.UJ ε), (H : Set (Formalism.REAL.UJ ε)) = S ∧ IsClosed S := by sorry
