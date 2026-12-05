-- Prove2me | Theorems.hex_61.hex_65.Thm_GlobalTheory_UAut_dop_sum_comb
-- name    : GlobalTheory.UAut.dop_sum_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:59:43.026387+00:00
-- url     : https://prove2.me/theorems/6165d0d2-7e38-5284-a109-1b27758638c5
-- title:
--   UAut: dop sum comb
-- statement:
--   The UAut construction uses the dop sum comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L35-L40

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.dop_sum_comb {ι : Type} (s : Finset ι) (z : ι → List (ℝ → GAd σ J) →₀ ℂ) (f : GAd σ J → ℂ) :
    dop (∑ i ∈ s, z i) f = ∑ i ∈ s, dop (z i) f := by sorry
