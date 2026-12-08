-- Prove2me | Theorems.hex_8c.hex_d3.Thm_GlobalTheory_SiegelSetGL_continuous_pInfC
-- name    : GlobalTheory.SiegelSetGL.continuous_pInfC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:05:10.972915+00:00
-- url     : https://prove2.me/theorems/8cd36c45-4af0-5e20-91f0-ffbfb6e6eaee
-- title:
--   Siegel Set GL: continuous p Inf C
-- statement:
--   The Siegel Set GL construction uses the continuous p Inf C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetAdelicGLExistsCompactDecomposition.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetAdelicGLExistsCompactDecomposition.lean#L13-L16

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactConeDiagonalConjUpperTriangularStatement
import Definitions.hex_ee.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetAdelicGLExistsCompactDecomposition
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

theorem GlobalTheory.SiegelSetGL.continuous_pInfC : Continuous (pInf E) := by sorry
