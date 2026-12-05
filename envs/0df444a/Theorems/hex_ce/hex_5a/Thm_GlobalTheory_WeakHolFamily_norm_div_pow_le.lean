-- Prove2me | Theorems.hex_ce.hex_5a.Thm_GlobalTheory_WeakHolFamily_norm_div_pow_le
-- name    : GlobalTheory.WeakHolFamily.norm_div_pow_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:53:20.953876+00:00
-- url     : https://prove2.me/theorems/ce5af348-b334-5b0a-b868-41efd80eb65f
-- title:
--   Weak Hol Family: norm div pow le
-- statement:
--   The Weak Hol Family construction uses the norm div pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordHolomorphicAndUniform.lean#L159-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WordHolomorphicAndUniform.lean#L159-L175

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.WeakHolFamily.norm_div_pow_le {h : ℕ → ℝ} (h1 : ∀ n, 1 ≤ h n) {y : ℕ → ℂ} {B : ℝ} {N : ℕ}
    (hy : ∀ n, ‖y n‖ ≤ B * h n ^ N) (n : ℕ) :
    ‖y n * ((h n ^ n : ℝ) : ℂ)⁻¹‖ ≤ B * (1 + ∑ k ∈ Finset.range N, h k ^ N) := by sorry
