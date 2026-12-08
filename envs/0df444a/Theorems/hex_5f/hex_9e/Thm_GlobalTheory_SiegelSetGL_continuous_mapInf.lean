-- Prove2me | Theorems.hex_5f.hex_9e.Thm_GlobalTheory_SiegelSetGL_continuous_mapInf
-- name    : GlobalTheory.SiegelSetGL.continuous_mapInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:05:04.270204+00:00
-- url     : https://prove2.me/theorems/5f9edefc-e449-5d2a-95a0-6b0a433d36eb
-- title:
--   Siegel Set GL: continuous map Inf
-- statement:
--   The Siegel Set GL construction uses the continuous map Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetAdelicGLExistsCompactDecomposition.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetAdelicGLExistsCompactDecomposition.lean#L18-L19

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

theorem GlobalTheory.SiegelSetGL.continuous_mapInf : Continuous (GeneralLinearGroup.map (n := Fin a) (pInf E)) := by sorry
