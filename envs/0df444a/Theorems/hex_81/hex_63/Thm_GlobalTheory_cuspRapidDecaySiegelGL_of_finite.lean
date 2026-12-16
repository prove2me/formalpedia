-- Prove2me | Theorems.hex_81.hex_63.Thm_GlobalTheory_cuspRapidDecaySiegelGL_of_finite
-- name    : GlobalTheory.cuspRapidDecaySiegelGL_of_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:59:51.22926+00:00
-- url     : https://prove2.me/theorems/816307b1-4abb-5f7e-a847-eb06d00c23ba
-- title:
--   Global Theory: cusp Rapid Decay Siegel GL of finite
-- statement:
--   The Global Theory construction uses the cusp Rapid Decay Siegel GL of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRapidDecaySiegelGLOfFinite.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspRapidDecaySiegelGLOfFinite.lean#L13-L32

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_74.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRapidDecaySiegelConeRealPointsStatement
import Definitions.hex_12.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTranslatesSmoothFunctionOfCompactStatement
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealDiagonalInfGLEqPositiveIdeleDiagonalStatement
import Definitions.hex_30.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetAdelicGLExistsCompactDecompositionStatement
import Definitions.hex_9a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFormOperatorActStatement
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory

theorem GlobalTheory.cuspRapidDecaySiegelGL_of_finite (hfin : GlobalTheory.Published.AutomorphicFormsFiniteGL) :
    GlobalTheory.Published.CuspRapidDecaySiegelGL := by sorry
