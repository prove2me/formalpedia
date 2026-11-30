-- Prove2me | Theorems.hex_b4.hex_0a.Thm_P2M_GlobalTheory_Reg_ChartCompat_closure_genPt__9e12c543ebd1
-- name    : P2M_GlobalTheory_Reg_ChartCompat_closure_genPt__9e12c543ebd1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:25:22.634015+00:00
-- url     : https://prove2.me/theorems/b40aa552-f670-48f5-81bb-c430444e1bd9
-- title:
--   P2 M Global Theory Reg Chart Compat closure gen Pt  9e12c543ebd1: P2 M Global Theory Reg Chart Compat closure gen Pt  9e12c543ebd1
-- statement:
--   The P2 M Global Theory Reg Chart Compat closure gen Pt  9e12c543ebd1 construction uses the P2 M Global Theory Reg Chart Compat closure gen Pt  9e12c543ebd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ValuesEqOfCommonPoint.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ValuesEqOfCommonPoint.lean#L58-L60

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_c1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ValuesEqOfCommonPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartCompat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem P2M_GlobalTheory_Reg_ChartCompat_closure_genPt__9e12c543ebd1 (Z : Comp Xo c) : closure {genPt Z} = (Z : Set (Xo.XF c)) := by sorry

alias «GlobalTheory».«Reg».«ChartCompat».«closure_genPt'» := P2M_GlobalTheory_Reg_ChartCompat_closure_genPt__9e12c543ebd1
