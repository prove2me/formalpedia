-- Prove2me | Theorems.hex_85.hex_60.Thm_DynApproxIdx_Main_Wave17Counting_arithmetic17_static
-- name    : DynApproxIdx.Main.Wave17Counting.arithmetic17_static
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T09:11:39.183627+00:00
-- url     : https://prove2.me/theorems/856062f0-8c4b-5575-98b7-e8a3337cf2d7
-- title:
--   Closing arithmetic at the enlarged cell allowance
-- statement:
--   **Statement.** For a scale $s \ge 1$, a residual parameter $k \ge 1$, a restricted sequence $\sigma$ and any constant $C_0$, the closing interface's arithmetic holds at the enlarged cell allowance and the enlarged constant:
--
--   $$\mathrm{ScaleArithmetic}\bigl(c=2,\ e=3,\ C_0,\ K_{17}(C_0),\ k,\ s\bigr)$$
--
--   and the cell allowance of $\sigma$ fits the fixed-scale space with exponent three,
--   $$\mathrm{allocation}_{17}(0,1,k,s,\sigma) \;\le\; K_{17}(C_0)\cdot s\cdot \frac{2^k(\log_2 s)^k}{k!}\cdot(\log_2 s)^3,$$
--   where $E_{17} = \mathrm{growth}(U,M) + 35\,\mathrm{relay}(H)$ with $U = \mathrm{arenaSize}(0,1,s)$, $M = \mathrm{windowBound}(k,\sigma)$, $H = \mathrm{levels}(0,s) = 96\lceil\log_2 s\rceil$, and $K_{17}(C_0) = \max(C_0, 10^{16})$.
--
--   **Proof idea.** Both sides grow like a power of $\log_2 s$ and the comparison is a chain of coarse but explicit bounds. The raw arena growth and the splice window are quadratic in $\log_2 s$; one relay allowance is at most $83164538880000\,(\log_2 s)^4$ because $H \le 96(\log_2 s+1)$; hence
--   $$E_{17} \le (35\cdot 83164538880000 + 279531)(\log_2 s)^4 .$$
--   The published initial-cell count is at most $973\log_2 s$, the history length is at most $4s$, and the window is at most $4s+2$, so
--   $$\mathrm{allocation}_{17} \le (4s+2)\,\bigl((35\cdot 83164538880000 + 279531)(\log_2 s)^4\bigr) + \text{lower order},$$
--   which the constant $10^{16}$ absorbs with room, uniformly in $C_0$ and $k$. The three conjuncts of `ScaleArithmetic` are the same comparison at the three places it is used: the initial capacity, the multiplier $4 \le K\log_2^3 s$, and the overhead term.
--
--   **Why the constant is $10^{16}$ and not $10^{15}$.** The coarse coefficient above is $1.164\times10^{16}$, so the earlier base cannot fund it. The closing interface quantifies $K$ existentially, so raising it only weakens the time and space budgets; it is not claimed to be sharp.
--
--   **Role.** This is the arithmetic the assembly consumes at the parameter of record: it is what turns the image's cell bound into the `ScaleArithmetic` and space conjuncts of `Realizes`.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the space and error arithmetic of the fixed-scale machine at the cell allowance DynApproxIdx_Main_GrowthBudget17 (5ac56010-d716-551d-b023-ee0ca6f52858).

import Definitions.hex_5a.hex_c5.Def_DynApproxIdx_Main_GrowthBudget17
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface

open DynApproxIdx.Main DynBrooks FixedScaleInterface Wave17Counting

namespace DynApproxIdx.Main.Wave17Counting

theorem arithmetic17_static {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    ScaleArithmetic 2 3 C₀ (countingK17 C₀) k s ∧
      ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤
        countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
  sorry

end DynApproxIdx.Main.Wave17Counting
