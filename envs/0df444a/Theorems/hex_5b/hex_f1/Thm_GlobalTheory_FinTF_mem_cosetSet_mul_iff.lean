-- Prove2me | Theorems.hex_5b.hex_f1.Thm_GlobalTheory_FinTF_mem_cosetSet_mul_iff
-- name    : GlobalTheory.FinTF.mem_cosetSet_mul_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:37:34.98206+00:00
-- url     : https://prove2.me/theorems/5bf1cc17-bf65-587b-8323-b114388bee2d
-- title:
--   Fin TF: mem coset Set mul iff
-- statement:
--   The Fin TF construction uses the mem coset Set mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L188-L190

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FinTF.mem_cosetSet_mul_iff (Γ K : Subgroup G) (x y : G) (γ : Γ) :
    γ ∈ cosetSet Γ K x (x * y) ↔ (QuotientGroup.mk (x⁻¹ * γ * x) : G ⧸ K) = QuotientGroup.mk y := by sorry
