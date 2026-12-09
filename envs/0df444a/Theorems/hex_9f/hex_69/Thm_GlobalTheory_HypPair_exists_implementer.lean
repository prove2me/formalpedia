-- Prove2me | Theorems.hex_9f.hex_69.Thm_GlobalTheory_HypPair_exists_implementer
-- name    : GlobalTheory.HypPair.exists_implementer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:42:47.205062+00:00
-- url     : https://prove2.me/theorems/9f695ff4-6e64-5cda-b87b-5f5dec00bf8e
-- title:
--   Hyp Pair: exists implementer
-- statement:
--   The Hyp Pair construction uses the exists implementer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L168-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L168-L209

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Invertible (2 : k)]
  {ψ : AddChar k ℂ} {κ : Type} [Fintype κ]

theorem GlobalTheory.HypPair.exists_implementer [CharZero k] {n : ℕ} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (σ : ((Fin n → k) × (Fin n → k)) ≃ₗ[k] ((Fin n → k) × (Fin n → k)))
    (hσ : ∀ w w', (σ w).1 ⬝ᵥ (σ w').2 - (σ w').1 ⬝ᵥ (σ w).2 = w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2) :
    ∃ T : (Module.End ℂ (SB (Fin n → k)))ˣ, ∀ w, T.val * schrS hψ (σ w) = schrS hψ w * T.val := by sorry
