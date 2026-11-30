-- Prove2me | Theorems.hex_a3.hex_76.Thm_NUS_common_cut_single
-- name    : NUS.common_cut_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:20.148775+00:00
-- url     : https://prove2.me/theorems/a376d9ea-95c1-427b-a544-fb29301e95b1
-- title:
--   NUS: common cut single
-- statement:
--   **Lemma 3.1 (Common-cut lemma), single family.**  A family of `≥ α·m`
--   configurations with pairwise distinct distinguished elements and pairwise distinct
--   multisets can be hit by a set of size `O_α(√m)`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L1229-L1258
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L1229-L1258

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u

theorem NUS.common_cut_single (α : ℝ) (hα : 0 < α) :
    ∃ (D : ℝ) (m₀ : ℕ), 0 < D ∧
      ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Configuration V)),
        m₀ ≤ Fintype.card V →
        α * Fintype.card V ≤ F.card →
        Set.InjOn Configuration.j (F : Set (Configuration V)) →
        Set.InjOn Configuration.τ (F : Set (Configuration V)) →
        ∃ T : Finset V, (T.card : ℝ) ≤ D * Real.sqrt (Fintype.card V) ∧
          ∃ c ∈ F, Hits T c := by sorry
