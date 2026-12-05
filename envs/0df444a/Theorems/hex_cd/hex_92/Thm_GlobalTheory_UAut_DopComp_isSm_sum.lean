-- Prove2me | Theorems.hex_cd.hex_92.Thm_GlobalTheory_UAut_DopComp_isSm_sum
-- name    : GlobalTheory.UAut.DopComp.isSm_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:54:02.219933+00:00
-- url     : https://prove2.me/theorems/cd922564-d4fd-5718-b31a-de8444b6ec14
-- title:
--   Dop Comp: is Sm sum
-- statement:
--   The Dop Comp construction uses the is Sm sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DopEqSum.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DopEqSum.lean#L19-L23

import Mathlib
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportWordMul
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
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
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.DopComp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.DopComp.isSm_sum {ι : Type} (s : Finset ι) (φ : ι → GAd σ J → ℂ) (h : ∀ i ∈ s, IsSm σ J (φ i)) :
    IsSm σ J (∑ i ∈ s, φ i) := by sorry
