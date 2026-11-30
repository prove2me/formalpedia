-- Prove2me | Theorems.hex_ba.hex_85.Thm_GlobalTheory_EmbConj_exists_isIsom_comp
-- name    : GlobalTheory.EmbConj.exists_isIsom_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:32.335727+00:00
-- url     : https://prove2.me/theorems/ba85a0f1-b7a6-424e-b6e0-b95e89cb3920
-- title:
--   Emb Conj: exists is Isom comp
-- statement:
--   The Emb Conj construction uses the exists is Isom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L131-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsomComp.lean#L131-L154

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

theorem GlobalTheory.EmbConj.exists_isIsom_comp : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ]
    [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (t₀ t : Λ →+* 𝓞_ℂ_[p]),
    ∃ γ : 𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p], IsIsom ℂ_[p] (Valued.v : Valuation ℂ_[p] NNReal) γ ∧
      t = (γ : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]).comp t₀ := by sorry
