-- Prove2me | Theorems.hex_50.hex_1a.Thm_GlobalTheory_T_Ahat_mul_and_R0_mul_mem_nfSpan_hats
-- name    : GlobalTheory.T.Ahat_mul_and_R0_mul_mem_nfSpan_hats
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:23.07049+00:00
-- url     : https://prove2.me/theorems/501aec08-d3d3-52a9-8a1a-d4e6bc521a3f
-- title:
--   T: Ahat mul and R0 mul mem nf Span hats
-- statement:
--   The T construction uses the Ahat mul and R0 mul mem nf Span hats property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGeneratorsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsPassGeneratorsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cc.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGenerators
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_9f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsPassGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.Ahat_mul_and_R0_mul_mem_nfSpan_hats : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ b ∈ bset d, ∀ y : ℂ, d.L.Ahat y * b ∈ nfSpan d (hats d.L) 0 0 1 ∧ d.L.R0 y * b ∈ nfSpan d (hats d.L) 0 0 1 := by sorry
