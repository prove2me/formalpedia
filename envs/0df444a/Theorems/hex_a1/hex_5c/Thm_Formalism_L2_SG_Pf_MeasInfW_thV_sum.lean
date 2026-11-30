-- Prove2me | Theorems.hex_a1.hex_5c.Thm_Formalism_L2_SG_Pf_MeasInfW_thV_sum
-- name    : Formalism.L2.SG.Pf.MeasInfW.thV_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:46:30.665036+00:00
-- url     : https://prove2.me/theorems/a15cfcbf-e393-5912-908b-9d48cb21de41
-- title:
--   Meas Inf W: th V sum
-- statement:
--   The Meas Inf W construction uses the th V sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L35-L38

import Mathlib
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.MeasInfW.thV_sum {ι : Type} (s : Finset ι) (v : InfinitePlace I.F) (f : ι → Fin I.n → TI I) :
    thV I v (∑ a ∈ s, f a) = ∑ a ∈ s, thV I v (f a) := by sorry
