-- Prove2me | Theorems.hex_9e.hex_75.Thm_GlobalTheory_CxForm_HolAtlas_isForm_del_dbar
-- name    : GlobalTheory.CxForm.HolAtlas.isForm_del_dbar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:22:22.132464+00:00
-- url     : https://prove2.me/theorems/9e754a41-8cc6-51db-8a36-005002dee414
-- title:
--   Hol Atlas: is Form del dbar
-- statement:
--   The Hol Atlas construction uses the is Form del dbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDelDbarSmooth.lean#L45-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolAtlasIsFormDelDbarSmooth.lean#L45-L68

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_9e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsDelOperatorDbarOperatorStatement
import Definitions.hex_d0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarChainRuleHolomorphicPullbackStatement
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.CxForm.HolAtlas.isForm_del_dbar {α : A.Fld} (hα : A.IsForm α) : A.IsForm (A.del α) ∧ A.IsForm (A.dbar α) := by sorry
