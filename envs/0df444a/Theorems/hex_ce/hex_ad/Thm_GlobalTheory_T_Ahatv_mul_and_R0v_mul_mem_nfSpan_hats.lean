-- Prove2me | Theorems.hex_ce.hex_ad.Thm_GlobalTheory_T_Ahatv_mul_and_R0v_mul_mem_nfSpan_hats
-- name    : GlobalTheory.T.Ahatv_mul_and_R0v_mul_mem_nfSpan_hats
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:25.25558+00:00
-- url     : https://prove2.me/theorems/ceadfa3d-ca5c-5daf-bcbf-fd2d302c1233
-- title:
--   T: Ahatv mul and R0v mul mem nf Span hats
-- statement:
--   The T construction uses the Ahatv mul and R0v mul mem nf Span hats property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MinusHatsPassGeneratorsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MinusHatsPassGeneratorsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_bb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsPassGenerators
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_08.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsPassGeneratorsStatement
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

theorem GlobalTheory.T.Ahatv_mul_and_R0v_mul_mem_nfSpan_hats : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ b ∈ bset d, ∀ y : ℂ, d.L.Ahatv y * b ∈ nfSpan d (hats d.L) 0 0 1 ∧ d.L.R0v y * b ∈ nfSpan d (hats d.L) 0 0 1 := by sorry
