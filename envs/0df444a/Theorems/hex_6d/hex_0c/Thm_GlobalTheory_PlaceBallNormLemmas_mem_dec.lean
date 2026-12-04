-- Prove2me | Theorems.hex_6d.hex_0c.Thm_GlobalTheory_PlaceBallNormLemmas_mem_dec
-- name    : GlobalTheory.PlaceBallNormLemmas.mem_dec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:16:51.756948+00:00
-- url     : https://prove2.me/theorems/6d0cb09d-d953-5e69-a30a-861e592d0a20
-- title:
--   Place Ball Norm Lemmas: mem dec
-- statement:
--   The Place Ball Norm Lemmas construction uses the mem dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L174-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseRangeOfIsAlgClosed.lean#L174-L183

import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PlaceBallNormLemmas
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
omit [NumberField E]

theorem GlobalTheory.PlaceBallNormLemmas.mem_dec (j : Ω →+* PadicAlgCl l) (g : Ω ≃ₐ[E] Ω) :
    g ∈ ReciprocityTheory.Gal.Dec (F := E) (ring j) ↔ ∀ x, ‖j (g x)‖ = ‖j x‖ := by sorry
