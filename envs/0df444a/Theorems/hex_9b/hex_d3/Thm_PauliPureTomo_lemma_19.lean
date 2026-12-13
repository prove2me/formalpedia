-- Prove2me | Theorems.hex_9b.hex_d3.Thm_PauliPureTomo_lemma_19
-- name    : PauliPureTomo.lemma_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:05.215486+00:00
-- url     : https://prove2.me/theorems/9bd3aab2-8341-5716-9c57-875060254018
-- title:
--   Lemma 19 (corrected: constants and one-stream $L$) — $L(x)$ locates $|x|$ within a factor $2.5$
-- statement:
--   There is $K_0$ such that for every $K\ge K_0$ there is $C>0$ such that for all $\alpha\in(0,1)$: $2.2\cdot2^{-J}\le2.2\alpha$ (so $2.2\cdot2^{-J}=O(\alpha)$), and for every fixed $x\in[-1,1]$, with probability at least $1-C\alpha^2$ over the stream defining $L(x)$:
--
--   - if $L(x)=j\in\{0,\dots,J\}$ then $0.9\cdot2^{-j}\le|x|\le2.2\cdot2^{-j}$;
--   - if $L(x)=J+1$ then $|x|\le2.2\cdot2^{-J}$.
--
--   Differences from the source:
--   - correction: constants $m_0=2000\log(1/\alpha)$ (Alg. 3), $m_0=1000\log(1/\alpha)$, $n_0=m_0/4$ (Alg. 4), $n_0=1000\log(1/\alpha^2)$ (proof of Lemma 19) → one parameter $K$: $n_0=K\lceil\log(1/\alpha)\rceil$, $m_0=4n_0$; the statement holds for all $K\ge K_0$; reason: the printed constants are mutually inconsistent and too small for Lemma 20 (with $m_0=1000\ln(1/\alpha)$, $v_k=0$: failure $\approx\alpha^{0.31}$, not $O(\alpha^2)$); the paper itself says “for small enough absolute constants in the algorithm” (p. 23). Excluded: the printed numerical constants
--   - correction: $L(x)$ from fresh streams of $n_b=4^Jn_0$ samples per level → $L(x)$ from one i.i.d. stream, $\bar Y_b$ the mean of its first $4^bn_0$ entries; reason: Level-Check uses nested prefixes of one stream and the coupling “$Z_{j,t}$ has the same distribution as $\mathbf 1[L(v_{k_{j,t}})=j]$” (p. 20) holds only for this $L$; the paper calls $L$ “the infinite version of Level-Check” (p. 19)
--   - correction: “$0.9\cdot2^{-j}\le\mathrm{len}(x)\le2.2\cdot2^{-j}$” → $|x|$; reason: typo: $x\in[-1,1]$ is a number; `len` is the string-length notation of Section 4 (page image p. 20 checked)
--   - reading: “with probability $1-O(\alpha^2)$” → probability $\ge1-C\alpha^2$ with $C$ depending only on $K$, uniform in $\alpha\in(0,1)$, $x$, $j$; reason: Section 5.2’s $O(\cdot)$ are uniform in $N$, $v$, $j$, $t$
--   - encoding: $J=\log_2(1/\alpha)$, $T_j=\alpha^{-2}/4^j$ → $J=\lceil\log_2(1/\alpha)\rceil$, $T_j=\lceil\alpha^{-2}/4^j\rceil$; reason: loop bounds must be integers
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 19, p. 20

import Mathlib
import Definitions.hex_ad.hex_af.Def_PauliPureTomo_levelOf

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Lemma 19, arXiv:2601.04444v2, p. 20 (with the repaired constants and the one-stream `L`;
the printed `len(x)` is `|x|`; the remark `2.2·2^{−J} = O(α)` is the first conjunct). `1 − O(α²)` reads `≥ 1 − Cα²` with `C` independent of `α`
and `x`. -/
theorem lemma_19 :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α < 1 →
      2.2 * ((1 : ℝ) / 2) ^ levelsJ α ≤ 2.2 * α ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        1 - C * α ^ 2 ≤ radProb x (levelLen K α) (fun y =>
          (levelOf K α y ≤ levelsJ α →
            0.9 * ((1 : ℝ) / 2) ^ levelOf K α y ≤ |x| ∧
              |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ levelOf K α y) ∧
          (levelOf K α y = levelsJ α + 1 → |x| ≤ 2.2 * ((1 : ℝ) / 2) ^ levelsJ α)) := by sorry

end PauliPureTomo
