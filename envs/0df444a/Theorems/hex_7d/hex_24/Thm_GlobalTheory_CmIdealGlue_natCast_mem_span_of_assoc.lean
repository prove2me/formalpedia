-- Prove2me | Theorems.hex_7d.hex_24.Thm_GlobalTheory_CmIdealGlue_natCast_mem_span_of_assoc
-- name    : GlobalTheory.CmIdealGlue.natCast_mem_span_of_assoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:53:53.930704+00:00
-- url     : https://prove2.me/theorems/7d241d4e-9eda-4994-8a12-000a06569aae
-- title:
--   Cm Ideal Glue: nat Cast mem span of assoc
-- statement:
--   The Cm Ideal Glue construction uses the nat Cast mem span of assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean#L124-L132

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]

theorem GlobalTheory.CmIdealGlue.natCast_mem_span_of_assoc (ℓ : ℕ) [Fact ℓ.Prime] {d e : ℤ_[ℓ] ⊗[ℤ] Λ} {D : Λ} {m : ℕ}
    (hmD : (m : Λ) ∈ Ideal.span {D}) (h : Associated (d * e) ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] D)) :
    (m : ℤ_[ℓ] ⊗[ℤ] Λ) ∈ Ideal.span {d} := by sorry
