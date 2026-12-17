-- Prove2me | Theorems.hex_51.hex_88.Thm_WernerNondistill_table_1
-- name    : WernerNondistill.table_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:34.939198+00:00
-- url     : https://prove2.me/theorems/51888009-5f1f-539c-81ee-106c5db1a4af
-- title:
--   Table 1 — the sixteen values of $\eta_k$ and $\gamma_k$, $k=2,\dots,9$, to twelve decimals
-- statement:
--   For $k=2,\dots,9$, $\eta_k$ and $\gamma_k$ agree with the printed twelve-decimal values within $5\cdot10^{-13}$:
--   $\eta_2=0.250000000000$, $\gamma_2=0.500000000000$; $\eta_3=0.165164800491$, $\gamma_3=0.166666666667$; $\eta_4=0.123133086084$, $\gamma_4=0.124103599697$; $\eta_5=0.098109482185$, $\gamma_5=0.098111200886$; $\eta_6=0.081523681041$, $\gamma_6=0.081955364899$; $\eta_7=0.069728502945$, $\gamma_7=0.069728504012$; $\eta_8=0.060912117517$, $\gamma_8=0.060914841075$; $\eta_9=0.054073411933$, $\gamma_9=0.054073411934$.
--
--   Differences from the source:
--   - reading: digits are rounded → each entry within half a unit of its twelfth decimal, 5·10⁻¹³; reason: the caption says the digits are rounded; a 40-digit recomputation reproduces all sixteen entries
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Table 1 (η_k and γ_k, k = 2,…,9), p. 18

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Table 1, p. 18: "The earlier constants `η_k` of [18] and the sharpened complement-pair constants
`γ_k`. Every entry was independently recomputed as the unique positive zero of `r_k` or `p_k`,
respectively; digits are rounded." Entries (k, η_k, γ_k): (2, 0.250000000000, 0.500000000000),
(3, 0.165164800491, 0.166666666667), (4, 0.123133086084, 0.124103599697),
(5, 0.098109482185, 0.098111200886), (6, 0.081523681041, 0.081955364899),
(7, 0.069728502945, 0.069728504012), (8, 0.060912117517, 0.060914841075),
(9, 0.054073411933, 0.054073411934).

Rounded: each entry within half a unit of its twelfth decimal (`5·10⁻¹³`).
-/

open Matrix

namespace WernerNondistill

/-- **Table 1.** The sixteen printed values of `η_k` and `γ_k`, `k = 2, …, 9`, each within
`5·10⁻¹³` (rounded to twelve decimals). -/
theorem table_1 :
      |eta 2 - 0.250000000000| ≤ 5 / 10 ^ 13 ∧ |gamma 2 - 0.500000000000| ≤ 5 / 10 ^ 13 ∧
      |eta 3 - 0.165164800491| ≤ 5 / 10 ^ 13 ∧ |gamma 3 - 0.166666666667| ≤ 5 / 10 ^ 13 ∧
      |eta 4 - 0.123133086084| ≤ 5 / 10 ^ 13 ∧ |gamma 4 - 0.124103599697| ≤ 5 / 10 ^ 13 ∧
      |eta 5 - 0.098109482185| ≤ 5 / 10 ^ 13 ∧ |gamma 5 - 0.098111200886| ≤ 5 / 10 ^ 13 ∧
      |eta 6 - 0.081523681041| ≤ 5 / 10 ^ 13 ∧ |gamma 6 - 0.081955364899| ≤ 5 / 10 ^ 13 ∧
      |eta 7 - 0.069728502945| ≤ 5 / 10 ^ 13 ∧ |gamma 7 - 0.069728504012| ≤ 5 / 10 ^ 13 ∧
      |eta 8 - 0.060912117517| ≤ 5 / 10 ^ 13 ∧ |gamma 8 - 0.060914841075| ≤ 5 / 10 ^ 13 ∧
      |eta 9 - 0.054073411933| ≤ 5 / 10 ^ 13 ∧ |gamma 9 - 0.054073411934| ≤ 5 / 10 ^ 13 := by sorry

end WernerNondistill
