-- Prove2me | Theorems.hex_51.hex_7c.Thm_GlobalTheory_EmbConj_exists_extension
-- name    : GlobalTheory.EmbConj.exists_extension
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:35:13.80253+00:00
-- url     : https://prove2.me/theorems/517c6266-b57b-4ebc-b46a-c44e5d48d0c3
-- title:
--   Emb Conj: exists extension
-- statement:
--   The Emb Conj construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L113-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L113-L129

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.EmbConj
open GlobalTheory.PadicComplexHost
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EmbConj.exists_extension (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ γ : ℂ_[p] ≃+* ℂ_[p], (∀ y : PadicAlgCl p, γ (y : ℂ_[p]) = ((σ y : PadicAlgCl p) : ℂ_[p])) ∧
      ∀ z, ‖γ z‖ = ‖z‖ := by sorry
