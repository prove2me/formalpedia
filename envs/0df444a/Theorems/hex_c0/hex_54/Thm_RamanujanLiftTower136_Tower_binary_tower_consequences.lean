-- Prove2me | Theorems.hex_c0.hex_54.Thm_RamanujanLiftTower136_Tower_binary_tower_consequences
-- name    : RamanujanLiftTower136.Tower.binary_tower_consequences
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:45:06.235569+00:00
-- url     : https://prove2.me/theorems/c0547006-c611-5fd9-b49e-7996e2fc6635
-- title:
--   Section 8: compatible walks $W_{n+1}J_n=J_nW_n$, persistent eigenvalues, and the sparsifier (8.2)
-- statement:
--   This formalizes the three consequences of the binary organization recorded in Section 8.
--
--   1. **Compatible walks and persistent eigenvalues (8.1), §8.2.** Let $\rho:W\to V$ be a label-preserving covering, meaning $\rho(\tilde f_j(v))=f_j(\rho(v))$ for every label $j$. Let $J h=h\circ\rho$ be the pullback. Then
--   $$\tilde A\,(Jh)=J\,(Ah),$$
--   which is (8.1) after dividing by the degree. Moreover, if $Ah=\lambda h$, then $\tilde A(Jh)=\lambda\,Jh$. So an eigenvalue introduced at one level persists at every higher level.
--
--   2. **Pullback of mean-zero functions.** For a two-sheeted cover $V\times\{0,1\}\to V$,
--   $$\sum_{(t,b)}h(t)=2\sum_t h(t).$$
--   In particular the pullback of a mean-zero function is mean-zero.
--
--   3. **Complete-graph sparsifier (8.2).** Let $L$ be a real symmetric $N\times N$ matrix with $L\mathbf 1=0$, let $d>0$ and $\sigma$ be real, and suppose that every mean-zero vector $w$ satisfies
--   $$(d-\sigma)\|w\|^2\le w^{\mathsf T}Lw\le(d+\sigma)\|w\|^2 .$$
--   Let $L_{K_N}=NI-J$ be the Laplacian of the complete graph. Then for every real vector $v$,
--   $$\Big(1-\frac\sigma d\Big)v^{\mathsf T}L_{K_N}v\;\le\;\frac Nd\,v^{\mathsf T}Lv\;\le\;\Big(1+\frac\sigma d\Big)v^{\mathsf T}L_{K_N}v .$$
--   With $L=L_n=dI-A_{n,p}$, $d=p+1$ and $\sigma=2\sqrt p$, the hypothesis is Proposition 5.1. The conclusion is (8.2), with $\varepsilon_p=2\sqrt p/(p+1)$.
--
--   **Formalization Note** In part 3 the spectral hypothesis on $\mathbf 1^\perp$ is phrased through Rayleigh quotients, which for a symmetric matrix is equivalent to the eigenvalue condition.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 8.1 equation (8.1), Section 8.2 ('If A_{n,p} h = λh, the covering identity gives A_{n+1,p} J_n h = λ J_n h. A mean-zero function remains mean-zero under pullback'), Section 8.3 equation (8.2)

import Mathlib
open Matrix

theorem RamanujanLiftTower136.Tower.binary_tower_consequences :
    (∀ {V W : Type} {d : ℕ} (f : Fin d → V → V) (g : Fin d → W → W) (ρ : W → V),
      (∀ j v, ρ (g j v) = f j (ρ v)) → ∀ h : V → ℂ,
        (∀ v, ∑ j, h (ρ (g j v)) = ∑ j, h (f j (ρ v))) ∧
        (∀ lam : ℂ, (∀ t, ∑ j, h (f j t) = lam * h t) →
          ∀ v, ∑ j, h (ρ (g j v)) = lam * h (ρ v))) ∧
    (∀ {V : Type} [Fintype V] (h : V → ℂ), ∑ x : V × Bool, h x.1 = 2 * ∑ t, h t) ∧
    (∀ {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ), Lᵀ = L → L *ᵥ (fun _ => 1) = 0 →
      ∀ d σ : ℝ, 0 < d →
      (∀ w : Fin N → ℝ, ∑ i, w i = 0 →
        (d - σ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (L *ᵥ w) ∧ w ⬝ᵥ (L *ᵥ w) ≤ (d + σ) * (w ⬝ᵥ w)) →
      ∀ v : Fin N → ℝ,
        (1 - σ / d) * (v ⬝ᵥ (((N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.of (fun _ _ => 1)) *ᵥ v))
          ≤ (N / d) * (v ⬝ᵥ (L *ᵥ v)) ∧
        (N / d) * (v ⬝ᵥ (L *ᵥ v)) ≤
          (1 + σ / d) * (v ⬝ᵥ (((N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.of (fun _ _ => 1)) *ᵥ v))) := by sorry
