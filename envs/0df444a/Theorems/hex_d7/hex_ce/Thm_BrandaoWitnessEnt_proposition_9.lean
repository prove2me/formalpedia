-- Prove2me | Theorems.hex_d7.hex_ce.Thm_BrandaoWitnessEnt_proposition_9
-- name    : BrandaoWitnessEnt.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:39.092477+00:00
-- url     : https://prove2.me/theorems/d7ce935a-8134-5a20-9c14-1beb3ff9981f
-- title:
--   Proposition 9 (corrected: $n\ge\min(d_A,d_B)-1$) — $E_D(\rho)\le LE_{n:1}(\rho)$
-- statement:
--   Let $\rho$ be a density operator on $\mathbb C^a\otimes\mathbb C^b$ and $n$ a real number with $n\ge1$ and $n\ge\min(|a|,|b|)-1$. Then the distillable entanglement satisfies
--   $$E_D(\rho)\le LE_{n:1}(\rho)=\log_2\big(1+E_{n:1}(\rho)\big).$$
--   Here $E_D$ is the supremum of the rates $R$ for which trace-preserving separable channels turn $\rho^{\otimes k}$ into $\lfloor Rk\rfloor$ singlets with fidelity tending to $1$. $E_{n:1}$ is the witnessed entanglement over all bipartite witnesses with $-nI\preceq W\preceq I$.
--
--   As printed, for every $n\ge1$, the statement is false when $n<\min(|a|,|b|)-1$. For $\rho=P^+_3$ and $n=1$: $E_{1:1}(P^+_3)\le1$, because $W\succeq-I$ gives $-\operatorname{Tr}(WP^+)\le1$. So $LE_{1:1}(P^+_3)\le1<\log_23=E_D(P^+_3)$.
--
--   Differences from the source:
--   - correction: ∀ n ≥ 1 → n ≥ 1 and n ≥ min(|a|, |b|) − 1; reason: counterexample ρ = P⁺_3, n = 1: LE_{1:1}(P⁺_3) ≤ 1 < log₂ 3 = E_D(P⁺_3); generally E_{n:1}(P⁺_d) = min(n, d − 1). The proof's Eq. (73) applies the n ≥ d branch of (54) to every n ≥ 1. For n ≥ D − 1, D = min(|a|, |b|), every witness W ⪯ I satisfies W ⪰ −(D − 1)I (−⟨ψ|W|ψ⟩ ≤ R_G(ψ) = (Σ c_i)² − 1 ≤ D − 1), so E_{n:1} = R_G and E_D ≤ log₂(1 + R_G). Excluded cases: n < min(|a|, |b|) − 1, which occur only when both dimensions are at least 3
--   - generalization: E_D under LOCC ([1]) → E_D under trace-preserving separable channels; reason: separable channels contain LOCC, so this E_D is at least the LOCC one and the upper bound implies the paper's
--   - reading: E_D(ρ), the distillable entanglement (cited from [1], not defined) → the supremum of rates R with singlet fidelity of Λ_k(ρ^{⊗k}) on ℂ^{2^{⌊Rk⌋}} ⊗ ℂ^{2^{⌊Rk⌋}} tending to 1; reason: the standard asymptotic definition in ebits, matching log₂ in LE
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 9, p. 12

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_68.hex_09.Def_BrandaoWitnessEnt_Distillation

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 9** (p. 12, Eq. (71)), corrected. For every density operator `ρ` on
`ℂ^a ⊗ ℂ^b` and every real `n` with `n ≥ 1` and `n ≥ min(|a|, |b|) − 1`, the distillable
entanglement (over trace-preserving separable channels) satisfies
`E_D(ρ) ≤ LE_{n:1}(ρ) = log₂(1 + E_{n:1}(ρ))`. As printed (every `n ≥ 1`) the statement fails
when `n < min(|a|, |b|) − 1`: for `ρ = P⁺_3`, `n = 1`, `LE_{1:1}(P⁺_3) ≤ 1 < log₂ 3 = E_D(P⁺_3)`. -/
theorem proposition_9 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℝ) (hn : 1 ≤ n) (hnD : (min (Fintype.card a) (Fintype.card b) : ℝ) - 1 ≤ n)
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsDensity ρ) :
    distillableEnt ρ ≤ LE n ρ := by sorry

end BrandaoWitnessEnt
