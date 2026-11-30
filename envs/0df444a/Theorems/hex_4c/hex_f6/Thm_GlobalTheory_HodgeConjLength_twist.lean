-- Prove2me | Theorems.hex_4c.hex_f6.Thm_GlobalTheory_HodgeConjLength_twist
-- name    : GlobalTheory.HodgeConjLength.twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:48.556057+00:00
-- url     : https://prove2.me/theorems/4cf68da6-6984-4dcf-8b66-1f765dc5755e
-- title:
--   Hodge Conj Length: twist
-- statement:
--   The Hodge Conj Length construction uses the twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L193-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L193-L228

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

theorem GlobalTheory.HodgeConjLength.twist {p : ℕ} (hσ : ∀ r, σ r = r ^ p) (i : A →ₛₗ[σ] B)
    (hi : ∀ (n : ℕ) (b : Basis (Fin n) R A), LinearIndependent R (fun k => i (b k)) ∧
      span R (Set.range fun k => i (b k)) = ⊤) (P : Submodule R A) :
    finrank R (span R (i '' (P : Set A))) = finrank R P ∧
    Module.length R (torsion R (B ⧸ span R (i '' (P : Set A)))) =
      p • Module.length R (torsion R (A ⧸ P)) ∧ Module.length R (torsion R (A ⧸ P)) ≠ ⊤ := by sorry
