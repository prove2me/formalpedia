-- Prove2me | Theorems.hex_be.hex_4e.Thm_MFHeisGibbs_coherent_band_comparison
-- name    : MFHeisGibbs.coherent_band_comparison
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T04:43:33.351775+00:00
-- url     : https://prove2.me/theorems/be4e44a4-3833-5ff2-9ab8-546c5e4531b3
-- title:
--   Band-limited comparison of coherent and Metropolis Dirichlet forms on the commutant of H
-- statement:
--   For the mean-field Heisenberg model on $n\ge 2$ qubits, $\beta>0$ and a continuous function $h$ satisfying the KMS relation, every operator $X$ commuting with $H_n$ satisfies
--   $$\Big(\min_{x\in[-\beta,0]}|h(x)|^2\Big)\,\mathcal E_{DM}(X)\le\mathcal E_C^{h}(X),$$
--   where $\mathcal E_{DM}$ is the Davies–Metropolis Dirichlet form and $\mathcal E_C^h$ the coherent Dirichlet form with filter $h$. This is the coherent bound (124) needed on the sectors $P_n$ and $R_n$. Proof idea: both forms decompose over Bohr frequencies $\nu$ of the single-site Pauli jumps, which satisfy $|\nu|\le1$; the KMS relation folds positive frequencies onto $[-\beta,0]$, giving a termwise comparison.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS

namespace MFHeisGibbs

/-- **Band-limited coherent/Metropolis comparison on `comm({H_n})`** (the step of Corollary 6 that
feeds (124) on `P_n` and `R_n`), Raikovich, Mák, Czabán, Gilyén, arXiv:2610.06818 (version dated
November 3, 2026, sha256 164d57ba…), pp.8, 14, 54–55. For a continuous `h` with the KMS relation
(no normalization), `β > 0` and `X ∈ comm({H_n})`:
`min_{x ∈ [−β, 0]} |h(x)|² · E_DM(X) ≤ E_C^h(X)`. -/
theorem coherent_band_comparison (h : ℝ → ℂ) (hh : KMSRel h) (β : ℝ) (hβ : 0 < β) (n : ℕ)
    (hn : 2 ≤ n) (X : Op n) (hX : X ∈ commH n) :
    sInf ((fun x => ‖h x‖ ^ 2) '' Set.Icc (-β) 0) * dirichlet β (LDM β n) X ≤
      dirichlet β (LC β h n) X := by sorry

end MFHeisGibbs
