-- Prove2me | Theorems.hex_c1.hex_4e.Thm_DaviesMFHeis_proposition_D_9
-- name    : DaviesMFHeis.proposition_D_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:43.484594+00:00
-- url     : https://prove2.me/theorems/c14e9807-596e-55d5-92b8-26b661e9bd0d
-- title:
--   Proposition D.9 — tail bounds for $\pi$ on the three left regions for $\beta>2$ (corrected: $H=-S^2_{\rm tot}/n$; $\beta$-dependent constant on $R^{(2)}_{\rm Left}$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition D.9.** There is $C>0$ such that for every $\beta>2$ there are $C_\beta>0$ and $N$ such that for all $n\ge N$ and every spin $m\in\mathcal S$, with $x_m=2m/n$ and
--
--   $$B_m=\frac n{Z_\beta}e^{\beta/2}(x_m+n^{-1})^2e^{-nf_\beta(x_m)},$$
--
--   1. if $x_m\in R^{(1)}_{\rm Left}=[0,n^{-1/2})$ then $\pi([0,x_m])\le C\,B_m$;
--   2. if $x_m\in R^{(2)}_{\rm Left}=[n^{-1/2},x_{\rm infl}]$ then $\pi([n^{-1/2},x_m])\le C_\beta\,B_m$;
--   3. if $x_m\in R^{(3)}_{\rm Left}=(x_{\rm infl},x^*-c_\beta]$ then $\pi([x_{\rm infl},x_m])\le C\,B_m$,
--
--   where $\pi([a,b])=\sum_{s\in\mathcal S,\ a\le x_s\le b}\pi(s)$.
--
--   **Formalization Note** The paper's ≲ (p. 38) asks for constants independent of β. For the bound on $R^{(2)}_{\rm Left}$ this is false: with the exact Gibbs measure, the smallest admissible constant tends, as $n\to\infty$, to about $0.14(\beta-2)^{-1/2}$ (0.43, 1.41, 4.5 at $\beta=2.1, 2.01, 2.001$), so no $\beta$-independent $C$ works even with an $N$ depending on $\beta$ (DISPROOF.md §6). That clause is stated with a constant $C_\beta$; the other two clauses keep one $C$ for all $\beta>2$.
--
--   Differences from the source:
--   - reading: ≲ (Eq. (D.8): constants independent of s, β, n, for n sufficiently large) → one C for all β > 2 in (D.44) and (D.46), a threshold N depending on β; reason: the convention of (D.8) as printed; the threshold 'n sufficiently large' depends on β through f_β
--   - correction: (D.45) with a β-independent constant → (D.45) with a constant C_β depending on β; reason: false as printed: for x_m ≈ (n(β−2))^{−1/2} ∈ R^(2)_Left the ratio π([n^{−1/2}, x_m]) / B_m tends (n → ∞) to ≈ 0.14 (β−2)^{−1/2}, unbounded as β ↓ 2 (exact π, n up to 10^8; DISPROOF.md §6); the proof's slope bound ½|f''_β(0)| n^{−1/2} (Lemma D.10) carries the factor 2 − β
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: x_infl := the zero of f''_β → x_infl = √(1 − 2/β); reason: the explicit zero of f''_β(x) = −β/2 + (1 − x²)^{−1}
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition D.9, p. 44

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition D.9** (p. 44), corrected: the `≲` of (D.8) asks for constants independent of `β`;
that holds for the bounds on `R^(1)_Left` and `R^(3)_Left` (one `C` for all `β > 2`, threshold `N`
depending on `β`), but on `R^(2)_Left` the constant must depend on `β` (it grows like
`(β − 2)^{−1/2}` as `β ↓ 2`; DISPROOF.md §6). For `m ∈ S` with `x_m = 2m/n` and
`B_m = (n/Z_β) e^{β/2} (x_m + n^{−1})² e^{−n f_β(x_m)}`: if `x_m ∈ R^(1)_Left` then `π([0, x_m]) ≤ C B_m`;
if `x_m ∈ R^(2)_Left` then `π([n^{−1/2}, x_m]) ≤ C_β B_m`; if `x_m ∈ R^(3)_Left` then
`π([x_infl, x_m]) ≤ C B_m` (masses of the spins whose `x_s` lies in the interval). -/
theorem proposition_D_9 :
    ∃ C > (0 : ℝ), ∀ β : ℝ, 2 < β → ∃ Cβ > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m ∈ spins n,
      (2 * m / n ∈ RLeft1 n → piX β n 0 (2 * m / n) ≤
        C * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) ∧
      (2 * m / n ∈ RLeft2 β n → piX β n ((n : ℝ) ^ (-(1 / 2 : ℝ))) (2 * m / n) ≤
        Cβ * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) ∧
      (2 * m / n ∈ RLeft3 β → piX β n (xInfl β) (2 * m / n) ≤
        C * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) := by sorry

end DaviesMFHeis
