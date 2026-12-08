-- Prove2me | Theorems.hex_da.hex_7b.Thm_TomamichelThesis_UCR_corollary_7_5
-- name    : TomamichelThesis.UCR.corollary_7_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:52.806803+00:00
-- url     : https://prove2.me/theorems/da7b528a-bacb-5a60-a6e5-1ec28f40a8a6
-- title:
--   Corollary 7.5 — von Neumann limits H(X|KB) + H(Y|KC) ≥ log 1/c*_K and H(X|B) + H(Y|C) ≥ log 1/c*(ρ_A,X,Y) (corrected: c_K read as c*_K)
-- statement:
--   Let $\rho\in\mathcal S_=(\mathcal H_{ABC})$, $\mathcal X=\{M_x\}$, $\mathcal Y=\{N_y\}$ two POVMs on $\mathcal H_A$ and $\mathcal K=\{P^k\}$ a projective measurement on $\mathcal H_A$. Then
--   $$H(X|KB)_\rho+H(Y|KC)_\rho\ge\log\frac1{c^*_{\mathcal K}}\quad\text{and}\quad H(X|B)_\rho+H(Y|C)_\rho\ge\log\frac1{c^*(\rho_A,\mathcal X,\mathcal Y)},$$
--   with $c^*_{\mathcal K}=\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|\sum_yP^kN_yP^kM_xP^kN_yP^k\|_\infty$ (Theorem 7.2) and $c^*(\rho_A,\mathcal X,\mathcal Y)=\min_{\mathcal K}\sum_k\operatorname{tr}(P^k\rho_A)\max_x\|P^k\sum_yN_yM_xN_y\|_\infty$, the minimum over all projective measurements $\mathcal K=\{P^k\}$ on $\mathcal H_A$ with $M_xP^k=P^kM_x$ and $N_yP^k=P^kN_y$ for all $x,y,k$ (Definition 7.2). $H(A|B)_\rho=H(\rho_{AB})-H(\rho_B)$ is the conditional von Neumann entropy (binary logarithm). The post-measurement states (7.16), (7.17) are $\rho_{XKB}=\sum_{x,k}|x\rangle\langle x|\otimes|k\rangle\langle k|\otimes\operatorname{tr}_{AC}(\sqrt{M_x}P^k\rho_{ABC}P^k\sqrt{M_x})$ and $\rho_{YKC}=\sum_{y,k}|y\rangle\langle y|\otimes|k\rangle\langle k|\otimes\operatorname{tr}_{AB}(\sqrt{N_y}P^k\rho_{ABC}P^k\sqrt{N_y})$. The post-measurement states are $\rho_{XB}=\sum_x|x\rangle\langle x|\otimes\operatorname{tr}_{AC}(\sqrt{M_x}\rho_{ABC}\sqrt{M_x})$ and $\rho_{YC}=\sum_y|y\rangle\langle y|\otimes\operatorname{tr}_{AB}(\sqrt{N_y}\rho_{ABC}\sqrt{N_y})$ (marginals of (7.6), (7.7))).
--
--   Differences from the source:
--   - correction: 'where $c_{\mathcal K}$ is defined in Theorem 7.2' (the displayed bound uses $c^*_{\mathcal K}$) → the bound with the effective $\mathcal K$-overlap `effKOverlap M N P (margA ρ)`; reason: typo: the displayed inequality and the proof ((7.36), p. 120, computes $c^*_{\mathcal K^n}=(c^*_{\mathcal K})^n$) use $c^*_{\mathcal K}$; the sentence refers to the quantity defined with it in Theorem 7.2. Excludes nothing
--   - encoding: $H(A|B)_\rho$ (Definition 4.3, p. 62) → `condEntropy ρ = vnEntropy ρ - vnEntropy (partialTraceLeft ρ)` with the published base-2 `ShadowTomography.QuantumLB.vnEntropy`; reason: $H(A|B)=H(AB)-H(B)$ with $H(\rho)=-\operatorname{tr}\rho\log\rho$, binary logarithm; same value
--   - encoding: $\min_{\mathcal K}$ in the effective overlap (Definition 7.2) over projective measurements commuting with $\mathcal X$ and $\mathcal Y$ → `effOverlap`: real `sInf` over all finite outcome types `κ : Type` and projective measurements `P : κ → Matrix a a ℂ` with `MeasCommute M P`, `MeasCommute N P`; reason: the set is nonempty ($\mathcal K=\{1_A\}$) and bounded below by $0$; the objective is continuous on the compact set of commuting projective measurements (zero projectors add nothing), so the infimum is the attained minimum
--   - encoding: $\operatorname{tr}(P^k\rho)$ → `(P k * margA ρ).trace.re`; reason: $\operatorname{tr}((P^k\otimes1_{BC})\rho_{ABC})=\operatorname{tr}(P^k\rho_A)$; same value
--   - encoding: finite-dimensional Hilbert spaces, operators, POVM elements and partial traces → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order, $\rho_{ABC}$ indexed by `(a × b) × c`), $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, classical registers $\sum_x|x\rangle\langle x|\otimes\omega_x$ as `cqState ω`, post-measurement states written directly in the grouping of the conditional entropy (e.g. $\rho_{XKB}$ on `x × (κ × b)`); reason: Lean convention; all spaces in the thesis are finite-dimensional (p. 34) and the regroupings are relabellings of the same operator; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Corollary 7.5, p. 120

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
import Definitions.hex_56.hex_2b.Def_TomamichelThesis_UCR_Entropies
import Definitions.hex_77.hex_d5.Def_TomamichelThesis_UCR_Measurements

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-- **Corollary 7.5**, arXiv:1203.2142v2, p. 120. Let `ρ ∈ S=(H_ABC)`, `X = {M_x}`, `Y = {N_y}` two
POVMs on `H_A` and `K = {P^k}` a projective measurement on `H_A`. Then the post-measurement states
(7.16) and (7.17) satisfy `H(X|KB)_ρ + H(Y|KC)_ρ ≥ log 1/c*_K` (`c*_K` the effective `K`-overlap of
Theorem 7.2), and the post-measurement states (7.6) and (7.7) satisfy
`H(X|B)_ρ + H(Y|C)_ρ ≥ log 1/c*(ρ_A, X, Y)` (conditional von Neumann entropies, binary log). -/
theorem corollary_7_5 {a b c x y κ : Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype x] [Fintype y] [Fintype κ]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq x] [DecidableEq y] [DecidableEq κ]
    (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ)
    (M : x → Matrix a a ℂ) (N : y → Matrix a a ℂ) (P : κ → Matrix a a ℂ)
    (hM : IsPOVM M) (hN : IsPOVM N) (hP : IsProjMeas P) :
    condEntropy (postXKB M P ρ) + condEntropy (postYKC N P ρ) ≥
        Real.logb 2 (1 / effKOverlap M N P (margA ρ)) ∧
      condEntropy (postXB M ρ) + condEntropy (postYC N ρ) ≥
        Real.logb 2 (1 / effOverlap (margA ρ) M N) := by sorry

end TomamichelThesis.UCR
