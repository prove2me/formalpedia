-- Prove2me | Theorems.hex_8d.hex_56.Thm_SmoothEntropyHT_lemma_1
-- name    : SmoothEntropyHT.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:57.034201+00:00
-- url     : https://prove2.me/theorems/8d56f1fc-dfa2-58dd-a430-a9851880baa0
-- title:
--   Lemma 1 — $\min_{\omega_B}D(\rho_{AB}\|\sigma_A\otimes\omega_B)=D(\rho_{AB}\|\sigma_A\otimes\rho_B)$
-- statement:
--   For a state $\rho_{AB}$ with $\rho_B=\operatorname{Tr}_A\rho_{AB}$ and every $\sigma_A\ge0$,
--   $$\min_{\omega_B\in D(H_B)}D(\rho_{AB}\|\sigma_A\otimes\omega_B)=D(\rho_{AB}\|\sigma_A\otimes\rho_B)\qquad(4),$$
--   i.e. $D(\rho_{AB}\|\sigma_A\otimes\rho_B)$ is the least value of $D(\rho_{AB}\|\sigma_A\otimes\omega_B)$ over states $\omega_B$.
--
--   Differences from the source:
--   - encoding: min over omega_B in D(H_B) → IsLeast of the set of values D(rho_AB || sigma_A ⊗ omega_B) over states omega_B, at the value for omega_B = rho_B; reason: IsLeast says exactly that the minimum exists and equals the right side
--   - encoding: relative entropy (can be negative since sigma_A is not normalized) with values in [-inf, +inf] (log 0 = -inf, +inf off support) → relative entropy (can be negative since sigma_A is not normalized) valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
--   - encoding: finite-dimensional Hilbert spaces H (Sec. II standing assumption) → C^d for a finite type d; operators Matrix d d C; reason: every finite-dimensional Hilbert space is isometric to C^d; all quantities are basis independent
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Lemma 1, p. 4

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Lemma 1, Eq. (4), p. 4: for a state `ρ_{AB}` with marginal `ρ_B = Tr_A ρ_{AB}` and any
positive semidefinite `σ_A`, `min_{ω_B ∈ D(H_B)} D(ρ_{AB} ‖ σ_A ⊗ ω_B) = D(ρ_{AB} ‖ σ_A ⊗ ρ_B)`:
the minimum over states `ω_B` exists and is attained at `ω_B = ρ_B` (values in `(−∞, +∞]`). -/
theorem lemma_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρAB : Matrix (a × b) (a × b) ℂ) (hρ : IsDensity ρAB)
    (σA : Matrix a a ℂ) (hσ : σA.PosSemidef) :
    IsLeast {v : EReal | ∃ ω : Matrix b b ℂ, IsDensity ω ∧ v = relEnt ρAB (σA ⊗ₖ ω)}
      (relEnt ρAB (σA ⊗ₖ ptraceA ρAB)) := by sorry

end SmoothEntropyHT
