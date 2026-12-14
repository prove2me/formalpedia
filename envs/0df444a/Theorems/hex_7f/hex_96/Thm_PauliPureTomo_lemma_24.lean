-- Prove2me | Theorems.hex_7f.hex_96.Thm_PauliPureTomo_lemma_24
-- name    : PauliPureTomo.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:05.229602+00:00
-- url     : https://prove2.me/theorems/7f9615d4-a103-5b29-99e6-81857d469f76
-- title:
--   Lemma 24 (corrected: constants and one-stream $L$) — $|\hat r_j-r_j|\le\tilde O(\alpha\sqrt{r_j}+\alpha^2)$
-- statement:
--   There is $K_0$ such that for every $K\ge K_0$ there are $C>0$ and $k\in\mathbb N$ such that for all $\alpha\in(0,1)$, $N\ge1$, $v\in[-1,1]^N$ and every $j\le J$, with probability at least $1-C\alpha^2$,
--   $$|\hat r_j-r_j|\le C(1+\log(1/\alpha))^k\big(\alpha\sqrt{r_j}+\alpha^2\big),\qquad r_j=\mathbb E_{k\sim[N]}\big[v_k^2\mathbf 1[L(v_k)=j]\big].$$
--
--   Differences from the source:
--   - correction: constants $m_0=2000\log(1/\alpha)$ (Alg. 3), $m_0=1000\log(1/\alpha)$, $n_0=m_0/4$ (Alg. 4), $n_0=1000\log(1/\alpha^2)$ (proof of Lemma 19) → one parameter $K$: $n_0=K\lceil\log(1/\alpha)\rceil$, $m_0=4n_0$; the statement holds for all $K\ge K_0$; reason: the printed constants are mutually inconsistent and too small for Lemma 20 (with $m_0=1000\ln(1/\alpha)$, $v_k=0$: failure $\approx\alpha^{0.31}$, not $O(\alpha^2)$); the paper itself says “for small enough absolute constants in the algorithm” (p. 23). Excluded: the printed numerical constants
--   - correction: $L(x)$ from fresh streams of $n_b=4^Jn_0$ samples per level → $L(x)$ from one i.i.d. stream, $\bar Y_b$ the mean of its first $4^bn_0$ entries; reason: Level-Check uses nested prefixes of one stream and the coupling “$Z_{j,t}$ has the same distribution as $\mathbf 1[L(v_{k_{j,t}})=j]$” (p. 20) holds only for this $L$; the paper calls $L$ “the infinite version of Level-Check” (p. 19)
--   - reading: “with probability $1-O(\alpha^2)$” → probability $\ge1-C\alpha^2$ with $C$ depending only on $K$, uniform in $\alpha\in(0,1)$, $x$, $j$; reason: Section 5.2’s $O(\cdot)$ are uniform in $N$, $v$, $j$, $t$
--   - reading: $\tilde O(\alpha\sqrt{r_j}+\alpha^2)$ → $C(1+\log(1/\alpha))^k(\alpha\sqrt{r_j}+\alpha^2)$; reason: $\tilde O$ hides polylogarithmic factors in $1/\alpha$ (the proof takes $\gamma=\Theta(\log(1/\alpha))$)
--   - encoding: $v\in[-1,1]^N$ → $N\ge1$; reason: $\mathbb E_{k\sim[N]}$ needs $[N]\neq\emptyset$
--   - encoding: $J=\log_2(1/\alpha)$, $T_j=\alpha^{-2}/4^j$ → $J=\lceil\log_2(1/\alpha)\rceil$, $T_j=\lceil\alpha^{-2}/4^j\rceil$; reason: loop bounds must be integers
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 24, p. 21 (proof p. 22)

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 24, arXiv:2601.04444v2, p. 21 (repaired constants and `L`): with probability
`≥ 1 − Cα²`, `|r̂_j − r_j| ≤ Õ(α√r_j + α²)`, read as `C (1 + log(1/α))^k (α√r_j + α²)`. -/
theorem lemma_24 :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      ∀ (N : ℕ), 1 ≤ N → ∀ v : Fin N → ℝ, (∀ i, v i ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ j ≤ levelsJ α,
          1 - C * α ^ 2 ≤ rhatLevelProb K α v j (fun r =>
            |r - rTrue K α v j| ≤
              C * (1 + Real.log (1 / α)) ^ k * (α * Real.sqrt (rTrue K α v j) + α ^ 2)) := by sorry

end PauliPureTomo
