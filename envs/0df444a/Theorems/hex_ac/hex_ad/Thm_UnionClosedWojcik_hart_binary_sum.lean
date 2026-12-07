-- Prove2me | Theorems.hex_ac.hex_ad.Thm_UnionClosedWojcik_hart_binary_sum
-- name    : UnionClosedWojcik.hart_binary_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:07:04.486761+00:00
-- url     : https://prove2.me/theorems/acadb41c-de2b-5256-b285-8553b4cfa32a
-- title:
--   Hart's (1976) Exact Binary-Sum Inequality ($S_{\mathrm{bin}}(a) + S_{\mathrm{bin}}(b) + b \le S_{\mathrm{bin}}(a + b)$)
-- statement:
--   For all natural numbers $n, a, b \in \mathbb{N}$ with $a + b \le n$ and $b \le a$, the cumulative binary popcount sum satisfies Hart's exact subadditivity inequality:
--
--   $$S_{\mathrm{bin}}(a) + S_{\mathrm{bin}}(b) + b \;\le\; S_{\mathrm{bin}}(a + b).$$
--
--   This is the classical inductive core of the Hart–Harper down-set weight bound on the Boolean hypercube $\{0,1\}^r$, providing the exact combinatorial foundation for top-isolated Reimer packing.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `sBin_two_mul` and `sBin_two_mul_add_one` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L106-L166

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.hart_binary_sum (n : Nat) :
    ∀ a b : Nat, a + b ≤ n → b ≤ a → sBin a + sBin b + b ≤ sBin (a + b) := by sorry
