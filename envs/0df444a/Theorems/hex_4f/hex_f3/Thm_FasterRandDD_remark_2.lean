-- Prove2me | Theorems.hex_4f.hex_f3.Thm_FasterRandDD_remark_2
-- name    : FasterRandDD.remark_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:55.025004+00:00
-- url     : https://prove2.me/theorems/4ff34e37-569b-519f-83b7-f0dff3d197b5
-- title:
--   Remark 2 — sampling gDg† uniformly gives the same outcome statistics as implementing R
-- statement:
--   Let $\rho$ be a density matrix on $\mathcal H_S\otimes\mathcal H_B$ (finite-dimensional), $O=\sum_{i=1}^Fa_i\Pi_i$ an observable with distinct eigenvalues $a_i$ and spectral projections $\Pi_i$ (orthogonal projections, $\Pi_i\Pi_j=0$ for $i\ne j$, $\sum_i\Pi_i=I$), $G$ a finite nonempty set of system unitaries, $D$ unitary, $\mathcal R$ the channel (8), $\rho_g=(gDg^\dagger)\rho(gDg^\dagger)^\dagger$, $p_i=\operatorname{tr}(\Pi_i\mathcal R(\rho))$ and $q_{i,g}=\operatorname{tr}(\Pi_i\rho_g)/|G|$. Then $\sum_{g\in G}q_{i,g}=p_i$ for every $i$, and $\sum_{i,g}f(a_i)q_{i,g}=\sum_if(a_i)p_i$ for every $f:\mathbb R\to\mathbb R$: the sampled implementation and the direct implementation of $\mathcal R$ have the same outcome law, so $\mathbb E[f(Y)]=\mathbb E[f(X)]$.
--
--   Differences from the source:
--   - encoding: random variables X, Y with Pr(X = a_i) = p_i, Pr(Y = a_i) = q_{i,j}, and E[f(Y)] = E[f(X)] → the identities Σ_g q_{i,g} = p_i and Σ_{i,g} f(a_i) q_{i,g} = Σ_i f(a_i) p_i of the weights (complex traces, real by construction); reason: these identities are the remark's argument and determine both laws
--   - generalization: G the decoupling group → any finite nonempty set of system unitaries; reason: the identities use only that R averages over G; a decoupling group is such a set
--   - generalization: D a deterministic DD protocol → any unitary D on H_S⊗H_B; reason: the identities use only that ρ_j is the conjugation of ρ by g_jDg_j†; every DD propagator is unitary
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Remark 2 (Sec. V A), SM p. 19 (PDF p. 26)

import Mathlib
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD

open Matrix
open scoped Kronecker

/-!
Remark 2 (implementation of `R` with no sampling overhead) — Yi, Kim, Marvian, *Faster
Randomized Dynamical Decoupling*, arXiv:2409.18369v2, SM p. 19, Sec. V A (PDF p. 26).

A density `ρ` on `H_S ⊗ H_B` (finite bases `s`, `b`), an observable `O = Σ_{i=1}^F a_i Π_i` given by
its spectral decomposition (distinct eigenvalues `a_i`, spectral projections `Π_i`: orthogonal
projections with `Π_i Π_j = 0` for `i ≠ j` and `Σ_i Π_i = I`), a finite nonempty set `G` of system
unitaries, a unitary `D`, `R` the randomized channel (8),
`ρ_g = (gDg†) ρ (gDg†)†`, `p_i = tr(Π_i R(ρ))` and `q_{i,g} = tr(Π_i ρ_g)/|G|`. Then
`Σ_g q_{i,g} = p_i` for every `i`, and `Σ_{i,g} f(a_i) q_{i,g} = Σ_i f(a_i) p_i` for every
`f : ℝ → ℝ` (the sampled and the direct implementation give the same outcome law).
-/

namespace FasterRandDD

theorem remark_2 {s b : Type} [Fintype s] [DecidableEq s] [Fintype b] [DecidableEq b]
    (ρ : Matrix (s × b) (s × b) ℂ) (hρ : IsDensity ρ)
    (F : ℕ) (a : Fin F → ℝ) (ha : Function.Injective a)
    (Proj : Fin F → Matrix (s × b) (s × b) ℂ)
    (hProjproj : ∀ i, Proj i * Proj i = Proj i ∧ (Proj i).IsHermitian)
    (hProjorth : ∀ i j, i ≠ j → Proj i * Proj j = 0) (hProjsum : ∑ i, Proj i = 1)
    (G : Finset (Matrix s s ℂ)) (hGne : G.Nonempty)
    (hGu : ∀ g ∈ G, g ∈ Matrix.unitaryGroup s ℂ)
    (D : Matrix (s × b) (s × b) ℂ) (hD : D ∈ Matrix.unitaryGroup (s × b) ℂ) :
    let p : Fin F → ℂ := fun i =>
      (Proj i * randChannel (fun g : G => (g : Matrix s s ℂ)) D ρ).trace
    let q : Fin F → G → ℂ := fun i g =>
      (Proj i * conjChannel (liftSys b (g : Matrix s s ℂ) * D * (liftSys b (g : Matrix s s ℂ))ᴴ) ρ).trace /
        (G.card : ℂ)
    (∀ i, ∑ g, q i g = p i) ∧
      ∀ f : ℝ → ℝ, ∑ i, ∑ g, (f (a i) : ℂ) * q i g = ∑ i, (f (a i) : ℂ) * p i := by sorry
