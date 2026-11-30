-- Prove2me | Theorems.hex_4a.hex_32.Thm_GlobalTheory_T_ideals_eq_of_span_independent
-- name    : GlobalTheory.T.ideals_eq_of_span_independent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:30:29.711192+00:00
-- url     : https://prove2.me/theorems/4a320d7e-9b5b-419e-b024-3da5f1669f76
-- title:
--   T: ideals eq of span independent
-- statement:
--   The T construction uses the ideals eq of span independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealsEqOfSpanIndependent.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealsEqOfSpanIndependent.lean#L8-L9

import Mathlib
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdelicSL2
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealsEqOfSpanIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ideals_eq_of_span_independent : ∀ (A B R : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing R] [Algebra A R] {r : ℕ} (v : Fin r → B) (J₁ J₂ : Ideal (R ⊗[A] B)), J₁ ≤ J₂ → Submodule.span R (Set.range (fun k => Ideal.Quotient.mk J₁ ((1 : R) ⊗ₜ[A] v k))) = ⊤ → LinearIndependent R (fun k => Ideal.Quotient.mk J₂ ((1 : R) ⊗ₜ[A] v k)) → J₁ = J₂ := by sorry
