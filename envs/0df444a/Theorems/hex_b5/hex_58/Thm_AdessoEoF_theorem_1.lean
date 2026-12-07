-- Prove2me | Theorems.hex_b5.hex_58.Thm_AdessoEoF_theorem_1
-- name    : AdessoEoF.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:28.731987+00:00
-- url     : https://prove2.me/theorems/b55818a8-a155-508e-96cf-f53dc2f4b952
-- title:
--   Theorem 1 — affine extremality $E(\psi)+\lambda_{q,t}[\langle\hat D_t\rangle_\psi-d_t(q)]\ge\mathcal E(q)$
-- statement:
--   Let $|\psi\rangle$ be a normalized pure two-mode state with finite mean energy, $\hat D_t=(ta-b^\dagger)^\dagger(ta-b^\dagger)$, and $E(\psi)$ its entanglement entropy.
--
--   1. For all $0<q<t\le1$, $\lambda_{q,t}=-2q\ln q/[(t-q)(1-tq)]>0$ and
--   $$
--   E(\psi)+\lambda_{q,t}\big[\langle\hat D_t\rangle_\psi-d_t(q)\big]\ge\mathcal E(q).
--   $$
--   2. (Endpoint $q=t<1$.) If $0<t<1$ and $\langle\hat D_t\rangle_\psi=d_t(t)$, then $E(\psi)\ge\mathcal E(t)$.
--
--   The inequality is affine in an observable and can therefore be averaged over any ensemble, which controls the convex roof.
--
--   Differences from the source:
--   - encoding: the real inequality $E(\psi)+\lambda_{q,t}[\langle\hat D_t\rangle_\psi-d_t(q)]\ge\mathcal E(q)$ → the equivalent inequality $E(\psi)+\lambda_{q,t}\langle\hat D_t\rangle_\psi\ge\mathcal E(q)+\lambda_{q,t}d_t(q)$ in $[0,\infty]$; reason: all terms are nonnegative; moving the term $-\lambda d_t(q)$ across changes no instance and keeps a possibly infinite entropy meaningful
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - encoding: $E(\psi)=S(\rho_A)=-\sum_k c_k^2\ln c_k^2$ → von Neumann entropy (nats) of $\mathrm{Tr}_B|\psi\rangle\langle\psi|$ from a spectral decomposition, valued in $[0,\infty]$; reason: the eigenvalues of $\rho_A$ are the squared Schmidt coefficients; same value
--   - reading: at $q=t<1$, Eq. (8) holds by continuity: a pure state attaining $d_t(t)$ has entanglement at least $\mathcal E(t)$ → clause 2: $\langle\hat D_t\rangle_\psi=d_t(t)$ implies $E(\psi)\ge\mathcal E(t)$; reason: $\lambda_{t,t}$ is undefined; the second sentence of the page states the endpoint in this form
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Theorem 1, p. 2, Eq. (8)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal

namespace AdessoEoF

/-- **Theorem 1 (affine extremality).** arXiv:2608.01909v3, Theorem 1, p. 2, Eq. (8). Let `ψ` be a
normalized pure two-mode state with finite mean energy.
1. For all `0 < q < t ≤ 1`: `λ_{q,t} > 0` and
   `E(ψ) + λ_{q,t} ⟨D̂_t⟩_ψ ≥ ℰ(q) + λ_{q,t} d_t(q)`, i.e. `E(ψ) + λ_{q,t}[⟨D̂_t⟩_ψ − d_t(q)] ≥ ℰ(q)`.
2. (Endpoint `q = t < 1`.) If `0 < t < 1` and `⟨D̂_t⟩_ψ = d_t(t)`, then `E(ψ) ≥ ℰ(t)`.
`⟨D̂_t⟩_ψ = ‖(ta − b†)ψ‖²`; the inequality is stated in `[0, ∞]` after moving the negative term
`λ d_t(q)` to the other side. -/
theorem theorem_1 (ψ : TwoModeIdx → ℂ) (hψ : IsUnitVec ψ) (hE : energyVec ψ < ⊤) :
    (∀ q t : ℝ, 0 < q → q < t → t ≤ 1 →
      0 < lam q t ∧
      ENNReal.ofReal (calE q + lam q t * dt t q) ≤
        entEntropy ψ + ENNReal.ofReal (lam q t) * eprExp false t () () ψ) ∧
    (∀ t : ℝ, 0 < t → t < 1 → eprExp false t () () ψ = ENNReal.ofReal (dt t t) →
      ENNReal.ofReal (calE t) ≤ entEntropy ψ) := by sorry

end AdessoEoF
