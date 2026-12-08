-- Prove2me | Theorems.hex_a6.hex_08.Thm_GlobalTheory_SiegelSetGL_continuous_mapFin
-- name    : GlobalTheory.SiegelSetGL.continuous_mapFin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:05:00.49604+00:00
-- url     : https://prove2.me/theorems/a608fcf8-e9d7-53e4-b9b2-baa8f025421e
-- title:
--   Siegel Set GL: continuous map Fin
-- statement:
--   The Siegel Set GL construction uses the continuous map Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetAdelicGLExistsCompactDecomposition.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetAdelicGLExistsCompactDecomposition.lean#L21-L22

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactConeDiagonalConjUpperTriangularStatement
import Definitions.hex_ee.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetAdelicGLExistsCompactDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open Pointwise Matrix
open GlobalTheory GlobalTheory.SiegelSetGL
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)

theorem GlobalTheory.SiegelSetGL.continuous_mapFin : Continuous (GeneralLinearGroup.map (n := Fin a) (pFin E)) := by sorry
