-- Prove2me | Theorems.hex_9d.hex_b7.Thm_GlobalTheory_CxForm_GlobLin_target_mem_nhds
-- name    : GlobalTheory.CxForm.GlobLin.target_mem_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:18:24.106695+00:00
-- url     : https://prove2.me/theorems/9db73120-3a43-5c5b-9286-cfc60ffce09e
-- title:
--   Glob Lin: target mem nhds
-- statement:
--   The Glob Lin construction uses the target mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelDbarAdditiveComplexLinearOne.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelDbarAdditiveComplexLinearOne.lean#L27-L28

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.GlobLin
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.CxForm.GlobLin.target_mem_nhds (x : A.Pt) : (A.e x.1.1).target ∈ 𝓝 x.crd := by sorry
