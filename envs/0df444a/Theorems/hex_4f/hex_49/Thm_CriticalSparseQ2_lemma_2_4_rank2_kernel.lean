-- Prove2me | Theorems.hex_4f.hex_49.Thm_CriticalSparseQ2_lemma_2_4_rank2_kernel
-- name    : CriticalSparseQ2.lemma_2_4_rank2_kernel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:27:46.029465+00:00
-- url     : https://prove2.me/theorems/4f497787-9f07-515e-a207-69db13d0c437
-- title:
--   Lemma 2 4 rank2 kernel: **Lemma 2.4 (2D Kernel Identity for `M_0(R)`):**
-- statement:
--   **Lemma 2.4 (2D Kernel Identity for `M_0(R)`):**
--       Whenever `w1 * γ1 + w2 * γ2 + w3 * γ3 = 0`, the product `(G_0 γ)_i = r_i^2 γ_i` for `i = 1, 2, 3`,
--       directly certifying `M_0(R) z = 0` for `z = B^{-1}(∑ γ_j v_j)` in Eq. (2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_4_rank2_kernel` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L515-L559

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_4_rank2_kernel (g1 g2 g3 w1 w2 w3 r1 r2 r3 γ1 γ2 γ3 : Int)
    (h1 : g1 + w1 * w1 = r1 * r1)
    (h2 : g2 + w2 * w2 = r2 * r2)
    (h3 : g3 + w3 * w3 = r3 * r3)
    (hker : w1 * γ1 + w2 * γ2 + w3 * γ3 = 0) :
    g1 * γ1 + (-(w1 * w2)) * γ2 + (-(w1 * w3)) * γ3 = r1 * r1 * γ1 ∧
    (-(w2 * w1)) * γ1 + g2 * γ2 + (-(w2 * w3)) * γ3 = r2 * r2 * γ2 ∧
    (-(w3 * w1)) * γ1 + (-(w3 * w2)) * γ2 + g3 * γ3 = r3 * r3 * γ3 := by sorry
