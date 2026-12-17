-- Prove2me | Theorems.hex_ab.hex_9f.Thm_Young_Hybrid_card_outer_fibre_le
-- name    : Young.Hybrid.card_outer_fibre_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:16.400269+00:00
-- url     : https://prove2.me/theorems/ab9fdb0f-5bc4-51ca-9923-e5ed409139bb
-- title:
--   Lemma card_outer_fibre_le (module Multiplicity)
-- statement:
--   **(4.25)**: the outer tuples carrying a given $q_1$ number $\ll _\varepsilon  (q_1 Q)^\varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Multiplicity`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Multiplicity.lean#L267-L289

import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset Real
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.card_outer_fibre_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q q₁ : ℕ) (A B : Finset ℕ), 0 ∉ A → B ⊆ Icc 1 Q → q₁ ≠ 0 →
      (#(((A ×ˢ B).image fun x ↦ outer x.1 x.2).filter fun o ↦
        ∃ x, validInner A B o x ∧ x.1 * oX₁ o = q₁) : ℝ) ≤
          C * (q₁ : ℝ) ^ ε * (Q : ℝ) ^ ε := by sorry
