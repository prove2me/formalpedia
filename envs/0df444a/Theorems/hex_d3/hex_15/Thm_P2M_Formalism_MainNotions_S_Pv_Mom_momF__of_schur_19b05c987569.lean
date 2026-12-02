-- Prove2me | Theorems.hex_d3.hex_15.Thm_P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_19b05c987569
-- name    : P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_19b05c987569
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:47.801509+00:00
-- url     : https://prove2.me/theorems/d31582e6-f4f3-557c-b811-663c0414c908
-- title:
--   P2 M Formalism Main Notions S Pv Mom mom F  of schur 19b05c987569: P2 M Formalism Main Notions S Pv Mom mom F  of schur 19b05c987569
-- statement:
--   The P2 M Formalism Main Notions S Pv Mom mom F  of schur 19b05c987569 construction uses the P2 M Formalism Main Notions S Pv Mom mom F  of schur 19b05c987569 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L40-L42

import Definitions.hex_ce.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomMain
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_b7.hex_3c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotInv
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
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
open MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ)

theorem P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_19b05c987569 (hBS : BesselSchurF' Fm Cg cb Cu cT CT C0) (hM1 : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne)
    (hSm : Formalism.MainNotions.LowestKTypeMultiplicity.KFinSmooth) : MomF' Fm Cg cb Cu cT CT C0 := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«Mom».«momF'_of_schur» := P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_19b05c987569
