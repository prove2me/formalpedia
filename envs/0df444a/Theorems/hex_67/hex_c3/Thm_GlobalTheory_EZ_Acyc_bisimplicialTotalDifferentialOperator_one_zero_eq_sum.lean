-- Prove2me | Theorems.hex_67.hex_c3.Thm_GlobalTheory_EZ_Acyc_bisimplicialTotalDifferentialOperator_one_zero_eq_sum
-- name    : GlobalTheory.EZ.Acyc.bisimplicialTotalDifferentialOperator_one_zero_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:56.212232+00:00
-- url     : https://prove2.me/theorems/67c3f43b-1547-551e-9c3e-ad950f522c44
-- title:
--   Acyc: bisimplicial Total Differential Operator one zero eq sum
-- statement:
--   The Acyc construction uses the bisimplicial Total Differential Operator one zero eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BisimplicialOperatorChainsAcyclicPositiveDegree.lean#L114-L115

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ed.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommD
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Acyc
open GlobalTheory.EZ.AWChain

theorem GlobalTheory.EZ.Acyc.bisimplicialTotalDifferentialOperator_one_zero_eq_sum (q : ℕ) : dT 1 q 0 q = ∑ i ∈ Finset.range (0 + 1 + 1), ((-1 : ℤ) ^ i) • bop (fc 1 0 i) (idc q q) := by sorry
