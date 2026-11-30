-- Prove2me | Theorems.hex_d9.hex_81.Thm_Formalism_L2_SG_Pf_MeasInfW_mem_spanR_iff
-- name    : Formalism.L2.SG.Pf.MeasInfW.mem_spanR_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:46:30.730233+00:00
-- url     : https://prove2.me/theorems/d981fef2-b460-5026-a7b3-c38c6dbb35fc
-- title:
--   Meas Inf W: mem span R iff
-- statement:
--   The Meas Inf W construction uses the mem span R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L66-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/ConjSubMulVec.lean#L66-L97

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

theorem Formalism.L2.SG.Pf.MeasInfW.mem_spanR_iff {m : ℕ} (Y : Fin m → Fin I.n → I.E) (t : Set (Fin m)) (w : Fin I.n → TI I) :
    w ∈ Formalism.L2.SG.Sub.spanR (F := I.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) Y t ↔
      ∀ v, thV I v w ∈ Submodule.span ℂ ((fun a => phV I v (Y a)) '' t) := by sorry
