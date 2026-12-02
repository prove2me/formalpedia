-- Prove2me | Theorems.hex_a1.hex_ea.Thm_P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_819ef615b152
-- name    : P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_819ef615b152
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:56.683361+00:00
-- url     : https://prove2.me/theorems/a1eaa537-0a18-57d0-9994-b9f2490d3958
-- title:
--   P2 M Formalism Main Notions S Pv Mom mom Norm  closed 819ef615b152: P2 M Formalism Main Notions S Pv Mom mom Norm  closed 819ef615b152
-- statement:
--   The P2 M Formalism Main Notions S Pv Mom mom Norm  closed 819ef615b152 construction uses the P2 M Formalism Main Notions S Pv Mom mom Norm  closed 819ef615b152 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L23-L26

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

theorem P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_819ef615b152 (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hBS : BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn) (hM1 : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne)
    (hSm : Formalism.MainNotions.LowestKTypeMultiplicity.KFinSmooth) : MomNorm' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«Mom».«momNorm'_closed» := P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_819ef615b152
