-- Prove2me | Theorems.hex_bd.hex_77.Thm_GlobalTheory_SectionProduct_tieS
-- name    : GlobalTheory.SectionProduct.tieS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:52:53.356554+00:00
-- url     : https://prove2.me/theorems/bd777a61-9581-514c-bec6-57482a305cb4
-- title:
--   Section Product: tie S
-- statement:
--   The Section Product construction uses the tie S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/FractionToIntegralSectionSmulEq.lean#L219-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/FractionToIntegralSectionSmulEq.lean#L219-L228

import Mathlib
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_50.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpC
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_PhRec
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BirationalOfFormRatiosFullTrdegStatement
import Definitions.hex_dc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompSplitRecord
import Definitions.hex_89.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CuspEqZeroOfGenericValues
import Definitions.hex_69.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveLocOfCountQAt
import Definitions.hex_a6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimesStatement
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPointsStatement
import Definitions.hex_10.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FractionToIntegralSectionSmulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BigRec
open GlobalTheory GlobalTheory.SectionProduct
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.SectionProduct.tieS : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF) (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)), CurveHyp h j hj hG ka wL wF G S g0 → InBasis G la → TieSSt h j hj hG hT G la g0 := by sorry
