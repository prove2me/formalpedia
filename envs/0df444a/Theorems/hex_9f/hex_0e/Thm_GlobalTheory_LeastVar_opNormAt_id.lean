-- Prove2me | Theorems.hex_9f.hex_0e.Thm_GlobalTheory_LeastVar_opNormAt_id
-- name    : GlobalTheory.LeastVar.opNormAt_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:28:07.94898+00:00
-- url     : https://prove2.me/theorems/9f0e285d-dcd8-5a89-bddd-376c645a4347
-- title:
--   Least Var: op Norm At id
-- statement:
--   The Least Var construction uses the op Norm At id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizeRightTranslateLowerBoun.lean#L121-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TruncatedLeastLatticeSizeRightTranslateLowerBoun.lean#L121-L131

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_7f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeRightTranslateLowerBoun
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.LeastVar

theorem GlobalTheory.LeastVar.opNormAt_id (I : AutInst) (x k : I.GA) (w : InfinitePlace I.E) :
    opNormAt (bas I) (frm I (x * k)) (bas I) (frm I x) w LinearMap.id =
      opN (uMat (k.1 (w.comap (algebraMap I.F I.E)))) := by sorry
