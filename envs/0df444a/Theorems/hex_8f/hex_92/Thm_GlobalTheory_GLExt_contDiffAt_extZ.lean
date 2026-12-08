-- Prove2me | Theorems.hex_8f.hex_92.Thm_GlobalTheory_GLExt_contDiffAt_extZ
-- name    : GlobalTheory.GLExt.contDiffAt_extZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:59:42.111265+00:00
-- url     : https://prove2.me/theorems/8f921681-63da-5d83-a71d-5cbef7f602ee
-- title:
--   GLExt: cont Diff At ext Z
-- statement:
--   The GLExt construction uses the cont Diff At ext Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionLieAlgebraPullbackDet.lean#L84-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionLieAlgebraPullbackDet.lean#L84-L121

import Mathlib
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_a5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionLieAlgebraPullbackDet
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_HCA_glH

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

theorem GlobalTheory.GLExt.contDiffAt_extZ {α : glG E a → ℂ} (hα : (glH E a).IsSmoothFun α) {x₀ : Lie E a} (hx₀ : x₀ ∈ invSet E a) :
    ContDiffAt ℝ ∞ (extZ α) x₀ := by sorry
