-- Prove2me | Theorems.hex_ce.hex_56.Thm_TomamichelThesis_UCR_theorem_7_7
-- name    : TomamichelThesis.UCR.theorem_7_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:57.859904+00:00
-- url     : https://prove2.me/theorems/ce56e86e-07c6-5c16-966f-e27794574883
-- title:
--   Theorem 7.7 — bipartite smooth UCR H^ε̂_min(X|B) + H^ε_max(Y|B) ≥ H^ε̃_min(A|B) − H^ε̃′_max(A′|YB) + log 1/c* − 4 log 2/ε̄² (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon\ge0$, $\bar\varepsilon>0$, $\tilde\varepsilon\ge0$, $\tilde\varepsilon'\ge0$ and $\rho_{AB}\in\mathcal S_\le(\mathcal H_{AB})$, let $\mathcal X=\{M_x\}$ and $\mathcal Y=\{N_y\}$ be two POVMs on $\mathcal H_A$, and let $\hat\varepsilon=7\bar\varepsilon+6\tilde\varepsilon+4\tilde\varepsilon'+8\varepsilon<\sqrt{\operatorname{tr}\rho}$. Then the post-measurement states (7.39) $\rho_{A'XB}=\sum_x|x\rangle\langle x|\otimes\sqrt{M_x}\rho_{AB}\sqrt{M_x}$ and (7.40) $\rho_{A'YB}=\sum_y|y\rangle\langle y|\otimes\sqrt{N_y}\rho_{AB}\sqrt{N_y}$ satisfy
--   $$H^{\hat\varepsilon}_{\min}(X|B)_\rho+H^\varepsilon_{\max}(Y|B)_\rho\ge H^{\tilde\varepsilon}_{\min}(A|B)_\rho-H^{\tilde\varepsilon'}_{\max}(A'|YB)_\rho+\log\frac1{c^*}-4\log\frac2{\bar\varepsilon^2},$$
--   with $c^*=c^*(\rho_A,\mathcal X,\mathcal Y)$, where $c^*(\rho_A,\mathcal X,\mathcal Y)=\min_{\mathcal K}\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|P^k\sum_yN_yM_xN_y\|_\infty$, the minimum over all projective measurements $\mathcal K=\{P^k\}$ on $\mathcal H_A$ with $M_xP^k=P^kM_x$ and $N_yP^k=P^kN_y$ for all $x,y,k$ (Definition 7.2). Logarithms are binary.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of Chapter 7 (e.g. (7.22), p. 115) uses this reading. Excludes nothing
--   - encoding: $\varepsilon,\tilde\varepsilon,\tilde\varepsilon'\ge0$, $\bar\varepsilon>0$, smoothing parameters $\hat\varepsilon,\varepsilon,\tilde\varepsilon,\tilde\varepsilon'$ → `7 * εbar + 6 * εt + 4 * εt' + 8 * ε < √(tr ρ)` (it implies the bound for the other three parameters); reason: standing assumption of Section 5.2.1 (p. 73): the ball $B^\varepsilon(\rho)$ and the smooth entropies are defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; the post-measurement states have the same trace as $\rho$ (the POVMs and $\mathcal K$ sum to $1$), so the condition only excludes cases where a printed quantity is undefined
--   - encoding: $\rho_{A'YB}$ (7.40) as the argument of $H_{\max}(A'|YB)$; $\rho_{XB}$, $\rho_{YB}$ its marginals → `bipAYB N ρ` on `a × (y × b)`; `bipXB M ρ`, `bipYB N ρ` on `x × b`, `y × b`; reason: regrouping of the same operator and its partial traces over $A'$; same values
--   - encoding: $\min_{\mathcal K}$ in the effective overlap (Definition 7.2) over projective measurements commuting with $\mathcal X$ and $\mathcal Y$ → `effOverlap`: real `sInf` over all finite outcome types `κ : Type` and projective measurements `P : κ → Matrix a a ℂ` with `MeasCommute M P`, `MeasCommute N P`; reason: the set is nonempty ($\mathcal K=\{1_A\}$) and bounded below by $0$; the objective is continuous on the compact set of commuting projective measurements (zero projectors add nothing), so the infimum is the attained minimum
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Theorem 7.7, p. 123

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Theorem 7.7**, arXiv:1203.2142v2, p. 123. Let `ε ≥ 0`, `ε̄ > 0`, `ε̃ ≥ 0`, `ε̃′ ≥ 0` and
`ρ_AB ∈ S≤(H_AB)`, `X = {M_x}` and `Y = {N_y}` two POVMs on `H_A`, and
`ε̂ = 7ε̄ + 6ε̃ + 4ε̃′ + 8ε` with `ε̂ < √tr ρ`. Then the post-measurement states (7.39) and (7.40)
satisfy `H^ε̂_min(X|B)_ρ + H^ε_max(Y|B)_ρ ≥ H^ε̃_min(A|B)_ρ − H^{ε̃′}_max(A′|YB)_ρ + log 1/c* − 4 log 2/ε̄²`
with `c* = c*(ρ_A, X, Y)`. -/
theorem theorem_7_7 {a b x y : Type} [Fintype a] [Fintype b] [Fintype x] [Fintype y]
    [DecidableEq a] [DecidableEq b] [DecidableEq x] [DecidableEq y]
    (ε εbar εt εt' : ℝ) (hε : 0 ≤ ε) (hεbar : 0 < εbar) (hεt : 0 ≤ εt) (hεt' : 0 ≤ εt')
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ)
    (hερ : 7 * εbar + 6 * εt + 4 * εt' + 8 * ε < Real.sqrt ρ.trace.re)
    (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) (hM : IsPOVM M) (hN : IsPOVM N) :
    smoothHmin (7 * εbar + 6 * εt + 4 * εt' + 8 * ε) (bipXB M ρ) + smoothHmax ε (bipYB N ρ) ≥
      smoothHmin εt ρ - smoothHmax εt' (bipAYB N ρ) +
        Real.logb 2 (1 / effOverlap (WildeQIT.partialTraceRight ρ) M N) -
          4 * Real.logb 2 (2 / εbar ^ 2) := by sorry

end TomamichelThesis.UCR
