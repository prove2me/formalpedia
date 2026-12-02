-- Prove2me | Theorems.hex_6e.hex_61.Thm_P2M_Formalism_L2_S_Pv_Mom_momF__a498c872a2cb
-- name    : P2M_Formalism_L2_S_Pv_Mom_momF__a498c872a2cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:59:01.080132+00:00
-- url     : https://prove2.me/theorems/6e618262-3178-5559-914e-3cdc5cef0767
-- title:
--   P2 M Formalism L2 S Pv Mom mom F  a498c872a2cb: P2 M Formalism L2 S Pv Mom mom F  a498c872a2cb
-- statement:
--   The P2 M Formalism L2 S Pv Mom mom F  a498c872a2cb construction uses the P2 M Formalism L2 S Pv Mom mom F  a498c872a2cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomNorm.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomNorm.lean#L10-L13

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_9b.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomNorm
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S

theorem P2M_Formalism_L2_S_Pv_Mom_momF__a498c872a2cb {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ)
    (hBS : Formalism.MainNotions.S.Pv.Mom.BesselSchurF' Fm Cg cb Cu cT CT C0) (hM1 : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) :
    Formalism.MainNotions.S.Pv.Mom.MomF' Fm Cg cb Cu cT CT C0 := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«momF'» := P2M_Formalism_L2_S_Pv_Mom_momF__a498c872a2cb
