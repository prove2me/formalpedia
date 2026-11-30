-- Prove2me | Theorems.hex_98.hex_57.Thm_GlobalTheory_T_stone_weierstrass_finite_rep
-- name    : GlobalTheory.T.stone_weierstrass_finite_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:37.716822+00:00
-- url     : https://prove2.me/theorems/9857fa68-2b40-5f61-a22c-668d40682ee7
-- title:
--   T: stone weierstrass finite rep
-- statement:
--   The T construction uses the stone weierstrass finite rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRepStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneWeierstrassFiniteRepStatement.lean#L6-L12

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep
import Mathlib
import Definitions.hex_28.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stone_weierstrass_finite_rep : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (Q : Subgroup G), IsCompact (Q : Set G) →
    ∀ (d : ℕ) (ρ : Q →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ → ∀ A : Subalgebra ℂ (G → ℂ), (∀ f ∈ A, Continuous f) → (∀ f ∈ A, star f ∈ A) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
      (∀ f ∈ A, ∃ V : Submodule ℂ (G → ℂ), FiniteDimensional ℂ V ∧ f ∈ V ∧ (∀ w ∈ V, w ∈ A) ∧ ∀ w ∈ V, ∀ q ∈ Q, (fun g => w (q * g)) ∈ V) →
      ∀ v : Fin d → ℂ, ∃ f : Fin d → G → ℂ, (∀ i, f i ∈ A) ∧ (∀ i, f i 1 = v i) ∧
        ∀ (q : Q) (g : G), (fun i => f i ((q : G) * g)) = Matrix.mulVec (ρ q) (fun i => f i g) := by sorry
