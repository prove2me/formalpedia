-- Prove2me | Theorems.hex_9b.hex_79.Thm_LocalLindbladLearn_theorem_3_7
-- name    : LocalLindbladLearn.theorem_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:41.427979+00:00
-- url     : https://prove2.me/theorems/9b796397-ab47-59e8-ad80-45854f84cd5e
-- title:
--   Upper bound for PTM generator learning (Algorithm 1)
-- statement:
--   There are absolute constants $C,C'>0$ such that the following holds. Let $\mathcal L$ be an unknown $k$-local Lindbladian on $n\ge1$ qubits with $\lambda_{\mathrm{loc}}\le\Lambda$, and let $\varepsilon,\delta\in(0,1)$ with $\varepsilon<k\Lambda$. Run Algorithm 1 with constant $C$, i.e. with
--   $$T=\frac1{2k\Lambda},\quad q=\Big\lceil\log_2\frac{2k\Lambda}{\varepsilon}\Big\rceil,\quad N=\Big\lceil C\,\frac{3^{2k}k^2\Lambda^2q^4}{\varepsilon^2}\Big(k\log_2n+\log_2\frac2\delta\Big)\Big\rceil .$$
--   Writing $\mathcal K=k\log_2n+\log_2(2/\delta)$:
--
--   1. $\Pr\big[\max_{(v,w)\in\mathcal T_k}|\hat L_{vw}-L_{vw}|\ge\varepsilon\big]\le\delta$;
--   2. the experiment count is $qN\le C'q^5\frac{\Lambda^2}{\varepsilon^2}3^{2k}k^2\mathcal K$;
--   3. the total evolution time is $N\sum_{j=1}^qt_j\le C'q^5\frac{\Lambda}{\varepsilon^2}3^{2k}k\,\mathcal K$;
--   4. the classical processing uses at most $C'q^5\frac{\Lambda^2}{\varepsilon^2}3^{2k}k^3n^k\mathcal K$ operations.
--
--   Since $q=\tilde\Theta(1)$, these are the bounds $\tilde O(\frac{\Lambda^2}{\varepsilon^2}3^{2k}k^2(k\log n+\log\frac2\delta))$, $\tilde O(\frac{\Lambda}{\varepsilon^2}3^{2k}k(k\log n+\log\frac2\delta))$ and $\tilde O(\frac{\Lambda^2}{\varepsilon^2}3^{2k}k^3n^k(k\log n+\log\frac2\delta))$ of the paper.
--
--   Differences from the source:
--   - reading: $\tilde O(X)$ → $\le C'q^5X$ with $q=\lceil\log_2(2k\Lambda/\varepsilon)\rceil$ and an absolute $C'$; reason: the polylogarithmic factor hidden by $\tilde O$ is the power of $q$: $q^4$ in $N$ and one more $q$ in $qN$
--   - reading: "for a sufficiently large constant $C$" (Algorithm 1, line 3) → $\exists$ absolute $C>0$, chosen before $n,k,\Lambda,\varepsilon,\delta,\mathcal L$; reason: standard reading of an unspecified constant
--   - reading: classical processing time → the unit-cost operation count of the algorithm's loops (`alg1Cost`); reason: the paper fixes no machine model; the count follows the proof's accounting (Stage 1 $O(nqN)$, Stage 2 $O(kM_kqN)$)
--   - reading: Section 3 standing assumption $\varepsilon<k\Lambda$ (p. 18) → hypothesis `ε < k * Λ`; reason: stated once at the top of Section 3; it makes $q\ge1$
--   - encoding: an $n$-qubit, $k$-local Lindbladian (with $n,k\ge1$ implicit) → hypotheses `1 ≤ n`, `1 ≤ k`; reason: nondegeneracy: excludes only the empty system and the Lindbladian with no terms
--   - encoding: PTM entries $R_{vw}(t)$, $L_{vw}$ (real) → real parts of $2^{-n}\operatorname{tr}(\cdot)$; reason: the traces are real for a Lindbladian; same values
--   - encoding: experiment count and total evolution time of Algorithm 1 → `alg1Experiments q N = qN` and `alg1TotalTime = N Σ_{j=1}^q t_j`; reason: read off Algorithm 1, lines 4–11
--   - encoding: probability over the algorithm's randomness → finite sum over data sets of the product law of the $qN$ independent records; reason: the records are independent with the shadow record law at their nodes
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Theorem 3.7, p. 25 (PDF 27)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_2a.hex_29.Def_LocalLindbladLearn_Algorithm1
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Theorem 3.7 (Upper bound for PTM generator learning, p. 25, PDF 27), arXiv:2606.20535v3.
There are absolute constants `C, C' > 0` such that Algorithm 1 with constant `C` (so
`T = 1/(2kΛ)`, `q = ⌈log₂(2kΛ/ε)⌉`,
`N = ⌈C 3^{2k} k² Λ² q⁴/ε² (k log₂ n + log₂(2/δ))⌉`), run on any unknown `k`-local Lindbladian on
`n` qubits with local dynamical strength at most `Λ`, for any `ε, δ ∈ (0, 1)` with `ε < kΛ`:
1. errs by at least `ε` on some entry of `𝒯_k` with probability at most `δ`;
2. uses `qN ≤ C' q⁵ (Λ²/ε²) 3^{2k} k² (k log₂ n + log₂(2/δ))` experiments;
3. uses total evolution time `N Σ_j t_j ≤ C' q⁵ (Λ/ε²) 3^{2k} k (k log₂ n + log₂(2/δ))`;
4. uses `≤ C' q⁵ (Λ²/ε²) 3^{2k} k³ nᵏ (k log₂ n + log₂(2/δ))` classical operations. -/
theorem theorem_3_7 :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ Λ ε δ : ℝ, 0 < Λ → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ε < k * Λ → ∀ c : Coeffs n, IsLindbladCoeffs c → IsKLocal k c → LocalStrengthLE c Λ →
        let q := alg1q k Λ ε
        let T := alg1T k Λ
        let N := alg1N C n k Λ ε δ q
        let L := (k : ℝ) * Real.logb 2 n + Real.logb 2 (2 / δ)
        alg1Pr (gen c) q T N
            (fun D => ∃ p ∈ Tk n k, ε ≤ |alg1Estimate T D p.1 p.2 - ptmL c p.1 p.2|) ≤ δ ∧
          (alg1Experiments q N : ℝ) ≤
            C' * (q : ℝ) ^ 5 * (Λ ^ 2 / ε ^ 2) * (3 : ℝ) ^ (2 * k) * (k : ℝ) ^ 2 * L ∧
          alg1TotalTime q T N ≤
            C' * (q : ℝ) ^ 5 * (Λ / ε ^ 2) * (3 : ℝ) ^ (2 * k) * (k : ℝ) * L ∧
          (alg1Cost n k q N : ℝ) ≤
            C' * (q : ℝ) ^ 5 * (Λ ^ 2 / ε ^ 2) * (3 : ℝ) ^ (2 * k) * (k : ℝ) ^ 3 *
              (n : ℝ) ^ k * L := by sorry

end LocalLindbladLearn
