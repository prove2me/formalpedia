-- Prove2me | Theorems.hex_80.hex_9d.Thm_UnitaryMultFiniteFree_thm19_Un_rank2_kernel_nonneg
-- name    : UnitaryMultFiniteFree.thm19_Un_rank2_kernel_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:12:23.865626+00:00
-- url     : https://prove2.me/theorems/809d1339-7c99-56c6-bf23-bf5320562c83
-- title:
--   Thm19 Un rank2 kernel nonneg: ! ### Theorem 19: Universal Rank-2 Schur Kernel U_n Positivity (ALL n >= 3)
-- statement:
--   ! ### Theorem 19: Universal Rank-2 Schur Kernel U_n Positivity (ALL n >= 3)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnitaryMultFiniteFree.thm19_Un_rank2_kernel_nonneg` from `lean/UnitaryMultiplicativeFiniteFree.lean` (`ARR-2026-58BTC6TXED819AXF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unitary and Multiplicative Finite Free Information Theory: Heat Semigroups, Calogero-Moser Fisher Information, Schur-Cohn Superadditivity, Cramer-Rao Bounds, an", AIRR.SCIENCE record ARR-2026-58BTC6TXED819AXF, https://airr.science/papers/ARR-2026-58BTC6TXED819AXF/ — lean/UnitaryMultiplicativeFiniteFree.lean#L426-L430

theorem UnitaryMultFiniteFree.thm19_Un_rank2_kernel_nonneg (n w1 w2 : Int) (hn : 3 ≤ n) :
    0 ≤ (n - 2) * (w1 * w1) + n * (w2 * w2) := by sorry
