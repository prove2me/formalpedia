-- Prove2me | Theorems.hex_9d.hex_49.Thm_SutterCapApprox_theorem_2_11
-- name    : SutterCapApprox.theorem_2_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:28.910295+00:00
-- url     : https://prove2.me/theorems/9d49ff73-0fab-5b5c-820e-00624ad50f38
-- title:
--   Theorem 2.11 (corrected: Algorithm 1 Step 2 typo $\lambda_k\to\lambda_m$): a priori error bound (16) for Algorithm 1 and $\varepsilon$-complexity
-- statement:
--   Let $N\ge2$, $M\ge1$, $\rho_1,\dots,\rho_N$ density matrices on $\mathbb C^M$ with $\gamma=\min_x\min\operatorname{spec}\rho_x>0$ (Assumption 2.4), a cost $s\ge0$ and a budget $S\ge0$ with $\{p\in\Delta_N:\langle p,s\rangle=S\}\neq\emptyset$, and a starting point $\lambda_0\in H^M$. Put $D_1=\frac12(M\log(\gamma^{-1}\vee e))^2$, $D_2=\log N$ and, for $k\in\mathbb N$, the smoothing parameter $\nu=\nu(k)=\frac2{k+1}\sqrt{2D_1/D_2}$. After $k$ iterations of Algorithm 1 (with $L_\nu=2+1/\nu$, $\Lambda$ of radius $M\log(\gamma^{-1}\vee e)$) we obtain approximate solutions to (6) and (2),
--   $$\hat\lambda=y_k\in\Lambda,\qquad\hat p=\sum_{i=0}^k\frac{2(i+1)}{(k+1)(k+2)}p_\nu(\lambda_i)\in\Delta_N,\tag{15}$$
--   which satisfy
--   $$0\le F(\hat\lambda)+G(\hat\lambda)-I(\hat p,\rho)\le\frac4{k+1}\sqrt{2D_1D_2}+\frac{16D_1}{(k+1)^2}.\tag{16}$$
--   Thus the complexity of finding an $\varepsilon$-solution does not exceed $4\sqrt{2D_1D_2}\frac1\varepsilon+4\sqrt{D_1/\varepsilon}$ iterations: for every $\varepsilon>0$ and every $k\ge4\sqrt{2D_1D_2}/\varepsilon+4\sqrt{D_1/\varepsilon}$ the gap in (16) is at most $\varepsilon$.
--
--   Differences from the source:
--   - correction: Algorithm 1, Step 2: y_m = π_Λ(−(1/L_ν)(∇F(λ_m) + ∇G_ν(λ_m)) + λ_k) → y_m = π_Λ(−(1/L_ν)(∇F(λ_m) + ∇G_ν(λ_m)) + λ_m); reason: typo: k is the total number of iterations, not yet computed at step m; Nesterov's scheme [6] takes the gradient step from the current point
--   - encoding: N (input alphabet size), with D₂ = log N in the denominator of ν(k) → hypothesis 2 ≤ N; reason: for N = 1, D₂ = 0 and ν(k) is undefined (Lean's x/0 = 0 would give the illegal ν = 0); the capacity is trivially 0 there
--   - encoding: 'the complexity of finding an ε-solution does not exceed 4√(2D₁D₂)/ε + 4√(D₁/ε) iterations' → for every ε > 0 and every k ≥ 4√(2D₁D₂)/ε + 4√(D₁/ε), the gap of (16) with ν = ν(k) is ≤ ε; reason: the explicit meaning of the complexity sentence
--   - reading: 'Choose some λ_0 ∈ H^M' → the statement holds for every Hermitian starting point λ_0; reason: as printed; Nesterov's analysis [6] starts at the prox-center λ_0 = 0 (see MODERATION_NOTES)
--   - encoding: p_ν(λ), 'the optimal solution' of (11) → a maximizer of (11) chosen by Classical.epsilon; reason: under the hypotheses a maximizer exists and is unique (Proposition 2.9)
--   - encoding: G (and G_ν) as maxima over {p ∈ Δ_N : ⟨p, s⟩ = S} → hypothesis that this set is nonempty; reason: only excludes budgets for which the printed objects are undefined (maximum over an empty set)
--   - encoding: F(λ) = max_{σ ∈ D(H)} H(σ) − tr σλ (7) → its closed form log tr 2^{−λ} (9); reason: the equality is derived on p. 4 from Lemma 2.1
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Theorem 2.11, p. 7

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Theorem 2.11 ([6]), arXiv:1407.8202v1, p. 7. Consider the smoothing parameter
`ν = ν(k) = (2/(k+1)) √(2D₁/D₂)` with `D₁ = ½ (M log(γ⁻¹ ∨ e))²` and `D₂ = log N`. Then after
`k` iterations of Algorithm 1 we can generate the approximate solutions to (6) and (2),
`λ̂ = y_k ∈ Λ` and `p̂ = ∑_{i=0}^k (2(i+1)/((k+1)(k+2))) p_ν(λᵢ) ∈ Δ_N` (15), which satisfy
`0 ≤ F(λ̂) + G(λ̂) − I(p̂, ρ) ≤ (4/(k+1)) √(2D₁D₂) + 16D₁/(k+1)²` (16). Thus the complexity of
finding an `ε`-solution does not exceed `4√(2D₁D₂)/ε + 4√(D₁/ε)` iterations. -/
theorem theorem_2_11 {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ i, SuperaddPerm.IsDensity (ρ i))
    (hγ : 0 < gammaMin ρ)
    (s : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (S : ℝ) (hS : 0 ≤ S) (hfeas : (feasEq s S).Nonempty)
    (lam0 : Matrix (Fin M) (Fin M) ℂ) (hlam0 : lam0.IsHermitian) :
    let r : ℝ := lamRadius M (gammaMin ρ)
    let D1 : ℝ := r ^ 2 / 2
    let D2 : ℝ := Real.logb 2 N
    let ν : ℕ → ℝ := fun k => (2 / ((k : ℝ) + 1)) * Real.sqrt (2 * D1 / D2)
    let lamHat : ℕ → Matrix (Fin M) (Fin M) ℂ := fun k => discLamHat ρ s S (ν k) r lam0 k
    let pHat : ℕ → Fin N → ℝ := fun k => discPHat ρ s S (ν k) r lam0 k
    let gap : ℕ → ℝ := fun k => Fdual (lamHat k) + Gdual ρ s S (lamHat k) - holevoI ρ (pHat k)
    (∀ k : ℕ, lamHat k ∈ LamBall M r ∧ pHat k ∈ stdSimplex ℝ (Fin N) ∧ 0 ≤ gap k ∧
      gap k ≤ 4 / ((k : ℝ) + 1) * Real.sqrt (2 * D1 * D2) + 16 * D1 / ((k : ℝ) + 1) ^ 2) ∧
    ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
      4 * Real.sqrt (2 * D1 * D2) * (1 / ε) + 4 * Real.sqrt (D1 / ε) ≤ (k : ℝ) → gap k ≤ ε := by sorry

end SutterCapApprox
