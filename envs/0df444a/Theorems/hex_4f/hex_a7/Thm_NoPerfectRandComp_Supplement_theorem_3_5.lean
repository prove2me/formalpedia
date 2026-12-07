-- Prove2me | Theorems.hex_4f.hex_a7.Thm_NoPerfectRandComp_Supplement_theorem_3_5
-- name    : NoPerfectRandComp.Supplement.theorem_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-16T10:21:36.108206+00:00
-- url     : https://prove2.me/theorems/4fa7a633-d431-4a62-a0d6-f1903c1a5947
-- title:
--   Theorem 3.5 — majority family: $\mathrm{LR}(M_q)=O(m_q)$, $\mathrm{R}(M_q)=\Theta(m_q\log q)$, ratio $\Omega(\log N_q)$
-- statement:
--   **Majority family, linearised versus randomised.** Throughout, $q$ is odd, $\Gamma$ is the pointer-cell alphabet, $C = C_q$ and $\phi:\{0,1\}^C\to\Gamma$ is a surjective $\lfloor C/3\rfloor$-resilient cell map with $C\le K\,q\log q$ for a fixed $K>0$, $g_q$ is the Blais–Brody block built from $\phi$, $m_q = q^2C$ is its input length and $T_q = \mathrm{R}(g_q)$; $\log$ is $\log_2$. Every $\Theta$, $O$, $\Omega$ has explicit positive constants depending only on $K$ and holds for all odd $q\ge q_0$, for every such $C$ and $\phi$.
--
--   Let $M_q = \mathrm{Maj}_q\circ g_q^q$, a total function on $N_q = q\,m_q$ bits. Then $N_q = \Theta(q^4\log q)$ and
--   $$
--   \mathrm{LR}(M_q) = O(m_q),\qquad \mathrm{R}(M_q) = \Theta(m_q\log q),\qquad\text{so}\qquad \frac{\mathrm{R}(M_q)}{\mathrm{LR}(M_q)} = \Omega(\log N_q).
--   $$
--
--   Here $\mathrm{R}$ is bounded-error randomized query complexity (worst-case depth, error $\le 1/3$) and $\mathrm{LR}$ the linearised complexity of the base mission. The family separates $\mathrm{LR}$ from $\mathrm{R}$ by a logarithm on a total function, and provides the total inner function for which composition with a partial outer function saves $\Omega(\log q)$ (Corollary 3.6).
--
--   **Formalization Note** $\mathrm{LR}$ takes values in $[0,\infty]$; the ratio is stated as $c\log N_q\cdot\mathrm{LR}(M_q)\le\mathrm{R}(M_q)$.
--
--   Differences from the source:
--
--   - generalization: g_q built from Blais–Brody's fixed C_q/3-resilient map, C_q = Θ(q log q) → every odd q ≥ q₀, every C ≤ K q log₂ q and every surjective ⌊C/3⌋-resilient ϕ, with constants depending on K only; reason: the paper's map is one admissible ϕ (take K with C_q ≤ K q log q); the proofs use only resilience and C = Θ(q log q), and C ≥ log₂|Γ| ≥ q log₂ q follows from surjectivity
--   - encoding: Θ, O, Ω as family asymptotics in q → explicit constants 0 < c, C and a threshold q₀; ratio clauses multiplied out in ℝ≥0∞; reason: standard reading of the asymptotic notation; a multiplied-out ratio is equivalent because the denominator measure is finite
--   - encoding: N_q, the number of input bits → Fintype.card of the index type of the function; reason: the cardinality is the number of input bits
-- source:
--   Meiburg, No Perfect Randomized Composition, arXiv:2610.31638 (held version, sha256 5122a74a…), Theorem 3.5, p.10 (block g_q: §2.6, p.7, (5))

import Mathlib
import Definitions.hex_57.hex_f0.Def_NoPerfectRandComp_Reps
import Definitions.hex_91.hex_a3.Def_NoPerfectRandComp_LR
import Definitions.hex_f1.hex_26.Def_NoPerfectRandComp_Supplement_IsResilientMap
import Definitions.hex_dc.hex_64.Def_NoPerfectRandComp_Supplement_Mq
open scoped ENNReal

namespace NoPerfectRandComp

namespace Supplement

/-- Theorem 3.5 of Meiburg, *No Perfect Randomized Composition*, arXiv:2610.31638 (held version, sha256 5122a74a…aeae3), p.10 (majority family, linearised versus randomised):
`M_q = Maj_q ∘ g_q^q` is a total function on `N_q = Θ(q⁴ log q)` bits with
`LR(M_q) = O(m_q)`, `R(M_q) = Θ(m_q log q)`, so `R(M_q)/LR(M_q) = Ω(log N_q)`.

**Formalization Note** The family hypothesis is the paper's `C_q = Θ(log |Γ|) = Θ(q log q)` with Blais–Brody's
`⌊C_q/3⌋`-resilient map (§2.6, p.7), which the paper does not reprint: for every `K > 0` the
constants and the threshold depend on `K` only, and the bounds hold for every odd `q ≥ q₀`, every
`C ≤ K q log₂ q` and every surjective `⌊C/3⌋`-resilient `ϕ : {0,1}^C → Γ` (the lower bound
`C ≥ log₂ |Γ| ≥ q log₂ q` follows from surjectivity). `m_q = q² C` and `log` is `log₂`. `N_q` is the cardinality of the index type `[q] × ([q] × [q] × [C])`,
i.e. `q m_q`. `LR` is the published `ℝ≥0∞`-valued measure; the ratio clause is multiplied out. -/
theorem theorem_3_5 (K : ℝ) (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ q₀ : ℕ, ∀ (q Cq : ℕ) (ϕ : (Fin Cq → Bool) → PtrCell q),
      q₀ ≤ q → Odd q → (Cq : ℝ) ≤ K * q * Real.logb 2 q → IsResilientMap (Cq / 3) ϕ →
        c * (q : ℝ) ^ 4 * Real.logb 2 q ≤
            (Fintype.card (Fin q × (Fin q × Fin q × Fin Cq)) : ℝ) ∧
          (Fintype.card (Fin q × (Fin q × Fin q × Fin Cq)) : ℝ) ≤
            C * (q : ℝ) ^ 4 * Real.logb 2 q ∧
          LR (PartialFn.total (Mq q Cq ϕ)) ≤ ENNReal.ofReal (C * ((q ^ 2 * Cq : ℕ) : ℝ)) ∧
          c * ((q ^ 2 * Cq : ℕ) : ℝ) * Real.logb 2 q ≤ (Rt (Mq q Cq ϕ) : ℝ) ∧
          (Rt (Mq q Cq ϕ) : ℝ) ≤ C * ((q ^ 2 * Cq : ℕ) : ℝ) * Real.logb 2 q ∧
          ENNReal.ofReal
              (c * Real.logb 2 (Fintype.card (Fin q × (Fin q × Fin q × Fin Cq)))) *
            LR (PartialFn.total (Mq q Cq ϕ)) ≤ (Rt (Mq q Cq ϕ) : ℝ≥0∞) := by sorry

end Supplement

end NoPerfectRandComp
