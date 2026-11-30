-- Prove2me | Theorems.hex_4a.hex_5a.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_tie_ff7c7b478c71
-- name    : P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_tie_ff7c7b478c71
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:54.764438+00:00
-- url     : https://prove2.me/theorems/4a5af94b-7e70-5937-9260-120f20f0de7a
-- title:
--   P2 M Formalism L2 S Pv Mom bessel Schur F  of tie ff7c7b478c71: P2 M Formalism L2 S Pv Mom bessel Schur F  of tie ff7c7b478c71
-- statement:
--   The P2 M Formalism L2 S Pv Mom bessel Schur F  of tie ff7c7b478c71 construction uses the P2 M Formalism L2 S Pv Mom bessel Schur F  of tie ff7c7b478c71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/MomSchur.lean#L177-L180

import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_5b.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_BesselNVGClosed
import Definitions.hex_9b.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomNorm
import Definitions.hex_d5.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchur
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG]

theorem P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_tie_ff7c7b478c71 (hI : Formalism.FourierDecayAlt.ThreeDimData.Inputs) (hAt : Formalism.FourierDecayAlt.ThreeDimData.AtFormAdmOne)
    {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) (hT : ParamTieF Fm Cg cb Cu cT CT C0) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchurF' Fm Cg cb Cu cT CT C0 := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«besselSchurF'_of_tie» := P2M_Formalism_L2_S_Pv_Mom_besselSchurF__of_tie_ff7c7b478c71
