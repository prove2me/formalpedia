-- Prove2me | Theorems.hex_96.hex_97.Thm_GlobalTheory_LKRes_sigRes_mem_Kres
-- name    : GlobalTheory.LKRes.sigRes_mem_Kres
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:44:16.855954+00:00
-- url     : https://prove2.me/theorems/9697b546-63eb-5601-8544-d2e83513aa6f
-- title:
--   LKRes: sig Res mem Kres
-- statement:
--   The LKRes construction uses the sig Res mem Kres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigKQMemIntKQ.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigKQMemIntKQ.lean#L28-L36

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_ea.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPreservesIntegerRingStatement
import Definitions.hex_0d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigKQMemIntKQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
open GlobalTheory GlobalTheory.LKRes

theorem GlobalTheory.LKRes.sigRes_mem_Kres : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ),
    ∀ g ∈ Kres p K n r, sigRes p K n r g ∈ Kres p K n r := by sorry
