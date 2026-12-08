-- Prove2me | Theorems.hex_66.hex_b3.Thm_GlobalTheory_GLExt_detL_ne_zero
-- name    : GlobalTheory.GLExt.detL_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:58:27.898149+00:00
-- url     : https://prove2.me/theorems/66b355ec-d027-533e-9da2-9fbfeda5698b
-- title:
--   GLExt: det L ne zero
-- statement:
--   The GLExt construction uses the det L ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionLieAlgebraPullbackDet.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionLieAlgebraPullbackDet.lean#L44-L58

import Mathlib
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_a5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionLieAlgebraPullbackDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
open scoped ContDiff Topology
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open GlobalTheory GlobalTheory.GLExt
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.GLExt.detL_ne_zero {x : Lie E a} (hx : x ∈ invSet E a) : detL x ≠ 0 := by sorry
