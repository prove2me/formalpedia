-- Prove2me | Theorems.hex_bb.hex_e5.Thm_GlobalTheory_UAut_dop_single
-- name    : GlobalTheory.UAut.dop_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:59:58.196249+00:00
-- url     : https://prove2.me/theorems/bbe543ad-8312-59b2-9d19-6864aedd9895
-- title:
--   UAut: dop single
-- statement:
--   The UAut construction uses the dop single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportWordMul.lean#L30-L33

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

theorem GlobalTheory.UAut.dop_single (l : List (ℝ → GAd σ J)) (c : ℂ) (f : GAd σ J → ℂ) :
    dop (Finsupp.single l c) f = fun g => c * l.foldr lineDer f g := by sorry
