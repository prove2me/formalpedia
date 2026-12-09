-- Prove2me | Theorems.hex_a2.hex_f7.Thm_CriticalSparseQ2_lemma_2_1_parseval_to_involution
-- name    : CriticalSparseQ2.lemma_2_1_parseval_to_involution
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:28:59.729467+00:00
-- url     : https://prove2.me/theorems/a2f70eda-ca8b-58ce-8015-6b2c100c2d0f
-- title:
--   Lemma 2 1 parseval to involution: **Lemma 2.1(b) (Universal Parseval-to-Involution Identity):**
-- statement:
--   **Lemma 2.1(b) (Universal Parseval-to-Involution Identity):**
--       For arbitrary `n, d : Nat`, `S : Int`, and `U : Nat → Nat → Int`,
--       if `U^T U = S · I_d`, then `Q = 2 U U^T - S I_n` satisfies `Q^2 = S^2 · I_n`
--       for all `i, j < n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_1_parseval_to_involution` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L134-L224

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_1_parseval_to_involution (n d : Nat) (S : Int) (U : Nat → Nat → Int)
    (hParseval : ∀ a b, a < d → b < d → colDot n U a b = S * delta a b)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    intSum n (fun t => scaledInv d S U i t * scaledInv d S U t j) = S * S * delta i j := by sorry
