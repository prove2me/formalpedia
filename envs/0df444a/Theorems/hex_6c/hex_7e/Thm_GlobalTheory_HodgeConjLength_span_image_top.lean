-- Prove2me | Theorems.hex_6c.hex_7e.Thm_GlobalTheory_HodgeConjLength_span_image_top
-- name    : GlobalTheory.HodgeConjLength.span_image_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:47.536676+00:00
-- url     : https://prove2.me/theorems/6c7e94fa-41b3-4bff-9b30-80fa3a5bd34d
-- title:
--   Hodge Conj Length: span image top
-- statement:
--   The Hodge Conj Length construction uses the span image top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L231-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L231-L240

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {σ : R →+* R} {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B]
variable [IsDomain R] [IsDiscreteValuationRing R] [Module.Free R A] [Module.Finite R A]
omit [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.HodgeConjLength.span_image_top [Nontrivial R] (i : A →ₛₗ[σ] B)
    (hi : ∀ (n : ℕ) (b : Basis (Fin n) R A), LinearIndependent R (fun k => i (b k)) ∧
      span R (Set.range fun k => i (b k)) = ⊤) :
    span R (Set.range i) = ⊤ ∧ Module.Free R B ∧ Module.Finite R B ∧ finrank R B = finrank R A := by sorry
