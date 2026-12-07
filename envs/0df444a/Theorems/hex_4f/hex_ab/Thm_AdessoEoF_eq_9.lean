-- Prove2me | Theorems.hex_4f.hex_ab.Thm_AdessoEoF_eq_9
-- name    : AdessoEoF.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:02.291356+00:00
-- url     : https://prove2.me/theorems/4fab3000-5095-5f4b-bda8-c433e5688e90
-- title:
--   Eq. (9) — quantitative EPR witness of $E_F$ and $E_C$
-- statement:
--   Every finite-energy two-mode state $\rho$, Gaussian or not, obeys for all $0<q<t\le1$
--
--   $$
--   E_F(\rho)\ge\mathcal E(q)-\lambda_{q,t}\big[\mathrm{Tr}(\rho\hat D_t)-d_t(q)\big],
--   $$
--
--   and the same lower bound holds for the entanglement cost $E_C(\rho)=\lim_mE_F(\rho^{\otimes m})/m$. Taking the supremum over $0<q<t\le1$ gives Eq. (9).
--
--   The witness is accessible from two EPR variances.
--
--   Differences from the source:
--   - encoding: the real inequality $E(\psi)+\lambda_{q,t}[\langle\hat D_t\rangle_\psi-d_t(q)]\ge\mathcal E(q)$ → the equivalent inequality $E(\psi)+\lambda_{q,t}\langle\hat D_t\rangle_\psi\ge\mathcal E(q)+\lambda_{q,t}d_t(q)$ in $[0,\infty]$; reason: all terms are nonnegative; moving the term $-\lambda d_t(q)$ across changes no instance and keeps a possibly infinite entropy meaningful
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - reading: $E_C(\rho)=\lim_m E_F(\rho^{\otimes m})/m$ → $\liminf_m E_F(\rho^{\otimes m})/m$ in lower bounds; reason: the limit is not assumed to exist; a lower bound on the liminf is the strongest form
--   - encoding: $\sup_{0<q<t\le1}$ of the bound → the bound for every $0<q<t\le1$; reason: a lower bound for all parameters is the same as a lower bound for their supremum
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 2, Eq. (9); p. 17

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal

namespace AdessoEoF

/-- **Quantitative EPR witness, Eq. (9).** arXiv:2608.01909v3, p. 2 (and p. 17 for `E_C`). Every
finite-energy two-mode state `ρ` (Gaussian or not) obeys, for all `0 < q < t ≤ 1`,
`E_F(ρ) ≥ ℰ(q) − λ_{q,t}[Tr(ρD̂_t) − d_t(q)]`, and the same lower bound holds for the entanglement
cost `E_C(ρ) = lim_m E_F(ρ^{⊗m})/m`, here for `liminf_m E_F(ρ^{⊗m})/m`. Stated in `[0, ∞]` as
`E_F(ρ) + λ_{q,t} Tr(ρD̂_t) ≥ ℰ(q) + λ_{q,t} d_t(q)`; taking the supremum over `(q, t)` gives (9). -/
theorem eq_9 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (hE : energyMat ρ < ⊤)
    (q t : ℝ) (hq : 0 < q) (hqt : q < t) (ht : t ≤ 1) :
    ENNReal.ofReal (calE q + lam q t * dt t q) ≤
        EF ρ + ENNReal.ofReal (lam q t) * eprTrace false t () () ρ ∧
      ENNReal.ofReal (calE q + lam q t * dt t q) ≤
        ECinf ρ + ENNReal.ofReal (lam q t) * eprTrace false t () () ρ := by sorry

end AdessoEoF
