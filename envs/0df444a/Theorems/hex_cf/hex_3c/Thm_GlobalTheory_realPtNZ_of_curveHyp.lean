-- Prove2me | Theorems.hex_cf.hex_3c.Thm_GlobalTheory_realPtNZ_of_curveHyp
-- name    : GlobalTheory.realPtNZ_of_curveHyp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:16:24.589726+00:00
-- url     : https://prove2.me/theorems/cf3c8cc5-fde9-5860-a98f-e2f5a199ea53
-- title:
--   Global Theory: real Pt NZ of curve Hyp
-- statement:
--   The Global Theory construction uses the real Pt NZ of curve Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/RealPtNZOfCurveHyp.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/RealPtNZOfCurveHyp.lean#L25-L35

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_b7.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtMain
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_81.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralFramesModelInvertiblePushforward
import Definitions.hex_b0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NatCastMemMaximalIdealOfOverLa
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_70.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliExistenceAndModuliScheme
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Definitions.hex_47.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RealPtNZOfCurveHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
set_option maxHeartbeats 4000000

theorem GlobalTheory.realPtNZ_of_curveHyp : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF) (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO)), CurveHyp h j hj hG ka wL wF G S g0 → GenValInjSt h j hG → CompSplitSt h j hG → BIRSt h j hj hG G → 0 < wL.n → ∀ (hU : IsUnif (OsK (recPlus h j hj) la G.w) (unifO (recPlus h j hj) la G.N)) [∀ ζ : PtsG G la, IsDVRAt ζ], RealPtNZSt h j hj hG G la hU := by sorry
