-- Prove2me | Theorems.hex_d1.hex_d5.Thm_P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_at_ed52a4fe4d0f
-- name    : P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_at_ed52a4fe4d0f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:54.531124+00:00
-- url     : https://prove2.me/theorems/d1d532e2-5d48-5161-a73a-f17c709c8c1e
-- title:
--   P2 M Formalism Main Notions S Pv Mom mom Norm  closed at ed52a4fe4d0f: P2 M Formalism Main Notions S Pv Mom mom Norm  closed at ed52a4fe4d0f
-- statement:
--   The P2 M Formalism Main Notions S Pv Mom mom Norm  closed at ed52a4fe4d0f construction uses the P2 M Formalism Main Notions S Pv Mom mom Norm  closed at ed52a4fe4d0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L28-L31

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

theorem P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_at_ed52a4fe4d0f (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hBS : BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn) (hM1 : LowKOneAt D large₂ C' Cl Cg cb Cu cT CT C0 Cn)
    (hSm : Formalism.MainNotions.LowestKTypeMultiplicity.KFinSmooth) : MomNorm' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«Mom».«momNorm'_closed_at» := P2M_Formalism_MainNotions_S_Pv_Mom_momNorm__closed_at_ed52a4fe4d0f
