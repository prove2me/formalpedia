-- Prove2me | Theorems.hex_d6.hex_8e.Thm_TomamichelThesis_UCR_lemma_A_6
-- name    : TomamichelThesis.UCR.lemma_A_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:45.755942+00:00
-- url     : https://prove2.me/theorems/d68e5d6e-5819-5d48-b11d-e8a0292b683d
-- title:
--   Lemma A.6 — some ρ̄ ∈ B^{ε+2ε′}(ρ) with S_min(ρ̄_AB‖1_A⊗ρ_B) ≥ H^{ε′}_min(A|B)_ρ − log(2/ε²) (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon>0$, $\varepsilon'\ge0$ and $\rho\in\mathcal S_\le(\mathcal H_{AB})$ with $\varepsilon+2\varepsilon'<\sqrt{\operatorname{tr}\rho}$. Then there exists a state $\bar\rho\in B^{\varepsilon+2\varepsilon'}(\rho)$ such that
--   $$S_{\min}(\bar\rho_{AB}\|1_A\otimes\rho_B)\ge H^{\varepsilon'}_{\min}(A|B)_\rho-\log\frac2{\varepsilon^2}.$$
--   Logarithms are binary.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of Chapter 7 (e.g. (7.22), p. 115) uses this reading. Excludes nothing
--   - encoding: $\varepsilon>0$, $\varepsilon'\ge0$ → `0 < ε`, `0 ≤ ε'` and `ε + 2 * ε' < √(tr ρ)`; reason: standing assumption of Section 5.2.1 (p. 73): the ball $B^\varepsilon(\rho)$ and the smooth entropies are defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; the post-measurement states have the same trace as $\rho$ (the POVMs and $\mathcal K$ sum to $1$), so the condition only excludes cases where a printed quantity is undefined
--   - encoding: $S_{\min}(A\|B)=\sup\{\lambda:A\le2^{-\lambda}B\}$ (Eq. (6.10), p. 94) → `Smin A B : EReal`, the supremum of the qualifying $\lambda$ in the extended reals ($\bot$ when none qualifies); reason: the supremum of an empty set is $-\infty$ in the thesis's convention; a real `sSup` would give $0$ there; same values otherwise
--   - encoding: max / min over the compact $\varepsilon$-ball (Definition 5.2) and over $\sigma$ (Definitions 4.1, 4.2) → real `sSup` / `sInf`; reason: every set involved is nonempty and bounded for a nonzero operator and $\varepsilon<\sqrt{\operatorname{tr}\rho}$, and the optima are attained (Property i, p. 73), so the supremum and infimum are the thesis's maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma A.6, p. 157

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Lemma A.6**, arXiv:1203.2142v2, p. 157. Let `ε > 0`, `ε′ ≥ 0` and `ρ ∈ S≤(H_AB)` (with
`ε + 2ε′ < √tr ρ`, so that the balls and `H^{ε′}_min` are defined). Then there exists a state
`ρ̄ ∈ B^{ε+2ε′}(ρ)` such that `S_min(ρ̄_AB ‖ 1_A ⊗ ρ_B) ≥ H^{ε′}_min(A|B)_ρ − log(2/ε²)`. -/
theorem lemma_A_6 {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 ≤ ε') (ρ : Matrix (a × b) (a × b) ℂ)
    (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ) (hερ : ε + 2 * ε' < Real.sqrt ρ.trace.re) :
    ∃ ρbar ∈ epsBall (ε + 2 * ε') ρ,
      Smin ρbar ((1 : Matrix a a ℂ) ⊗ₖ WildeQIT.partialTraceLeft ρ) ≥
        ((smoothHmin ε' ρ - Real.logb 2 (2 / ε ^ 2) : ℝ) : EReal) := by sorry

end TomamichelThesis.UCR
