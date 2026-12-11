-- Prove2me | Theorems.hex_a9.hex_95.Thm_DaviesMFHeis_theorem_1_1
-- name    : DaviesMFHeis.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:42.129654+00:00
-- url     : https://prove2.me/theorems/a9950367-6816-5566-b45c-30a4ee288797
-- title:
--   Theorem 1.1 — $\mathrm{gap}(\mathcal L_{\rm loc})=\Theta(1)$ for $\beta<2$, $\Theta(n^{-1})$ for $\beta>2$, between $\Omega(n^{-1})$ and $O(n^{-1/2})$ at $\beta=2$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Theorem 1.1 (the spectral gap of $\mathcal L_{\rm loc}$).** Fix $\beta\ge0$. There are constants $0<c$, $0<C$, depending only on $\beta$, such that for every $n\ge1$:
--
--   1. if $\beta<2$: $\quad c\le \mathrm{gap}(\mathcal L_{\rm loc})\le C$;
--   2. if $\beta>2$: $\quad c\,n^{-1}\le \mathrm{gap}(\mathcal L_{\rm loc})\le C\,n^{-1}$;
--   3. if $\beta=2$: $\quad c\,n^{-1}\le \mathrm{gap}(\mathcal L_{\rm loc})\le C\,n^{-1/2}$.
--
--   Here $\mathrm{gap}(\mathcal L)$ is the smallest nonzero eigenvalue of $-\mathcal L$.
--
--   This is the main result: the Davies (heat-bath) dynamics of the mean-field quantum Heisenberg ferromagnet relaxes in time $O(1)$ above the critical temperature and in time $\Theta(n)$ below it.
--
--   **Formalization Note** The upper bound at β = 2 is stated at full strength although the paper gives no argument for it (its upper bounds, Theorem 3.21 and Lemma 3.23, cover β ≠ 2 only).
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - reading: Θ(·)/Ω(·)/O(·) as functions of n at fixed β → constants chosen after β (depending on β only) and before n, valid for every n ≥ 1; reason: the paper's convention (p. 3; footnote 10, p. 14); each gap is positive and finite for fixed n, so a bound for large n extends to all n by adjusting the constant
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Theorem 1.1, p. 3

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Theorem 1.1** (arXiv:2607.21798v1, p. 3). For every fixed `β ≥ 0` there are constants
`0 < c ≤ C` (depending on `β` only) such that for every `n ≥ 1`: `c ≤ gap(L_loc) ≤ C` if `β < 2`,
`c/n ≤ gap(L_loc) ≤ C/n` if `β > 2`, and `c/n ≤ gap(L_loc) ≤ C n^{−1/2}` if `β = 2`. -/
theorem theorem_1_1 (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (β < 2 → (c : EReal) ≤ gap (Lloc β n) ∧ gap (Lloc β n) ≤ (C : EReal)) ∧
      (2 < β → ((c / n : ℝ) : EReal) ≤ gap (Lloc β n) ∧
        gap (Lloc β n) ≤ ((C / n : ℝ) : EReal)) ∧
      (β = 2 → ((c / n : ℝ) : EReal) ≤ gap (Lloc β n) ∧
        gap (Lloc β n) ≤ ((C * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal)) := by sorry

end DaviesMFHeis
