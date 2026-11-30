-- Prove2me | Theorems.hex_87.hex_c9.Thm_NUS_common_cut
-- name    : NUS.common_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:02:53.495227+00:00
-- url     : https://prove2.me/theorems/87c9757c-fbb2-4dd7-94c1-b96becf08fc0
-- title:
--   NUS: common cut
-- statement:
--   **Lemma 3.1, "moreover" part.**  Given at most `m` such families on the same
--   ground set, a single set of size `O_α(√m)` hits all but at most `m/8` of them.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L1262-L1565
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L1262-L1565

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u

theorem NUS.common_cut (α : ℝ) (hα : 0 < α) :
    ∃ (D : ℝ) (m₀ : ℕ), 0 < D ∧
      ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ)
        (𝓕 : Fin q → Finset (Configuration V)),
        m₀ ≤ Fintype.card V →
        q ≤ Fintype.card V →
        (∀ k, α * Fintype.card V ≤ ((𝓕 k).card : ℝ)) →
        (∀ k, Set.InjOn Configuration.j (𝓕 k : Set (Configuration V))) →
        (∀ k, Set.InjOn Configuration.τ (𝓕 k : Set (Configuration V))) →
        ∃ T : Finset V, (T.card : ℝ) ≤ D * Real.sqrt (Fintype.card V) ∧
          ∃ Bad : Finset (Fin q), 8 * Bad.card ≤ Fintype.card V ∧
            ∀ k, k ∉ Bad → ∃ c ∈ 𝓕 k, Hits T c := by sorry
