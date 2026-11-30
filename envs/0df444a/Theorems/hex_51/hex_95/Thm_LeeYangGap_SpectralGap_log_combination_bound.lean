-- Prove2me | Theorems.hex_51.hex_95.Thm_LeeYangGap_SpectralGap_log_combination_bound
-- name    : LeeYangGap.SpectralGap.log_combination_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:42.721579+00:00
-- url     : https://prove2.me/theorems/519571af-5ca7-4d49-ba24-965b3a9b7bef
-- title:
--   Decay of the reflected log-partition combination $u_k$
-- statement:
--   Let $H$ be a Lee–Yang Hamiltonian on $n\ge1$ qubits, $h,\beta>0$, $M\ge2$, $\epsilon=\beta/M$ with $\epsilon h\le2$, $S\subseteq[n]$ and $1\le k\le M-1$. With $\Phi=\log Z_\epsilon$, $y_\star=e^{-2\epsilon h}$ and
--   $$u_k=\Phi(\sigma_0\sigma_ky_\star)+\Phi(y_\star)-\Phi(\sigma_0y_\star)-\Phi(\sigma_ky_\star),$$
--   one has
--   $$|u_k|\le\frac{64\,C_\star}{\epsilon h}\,e^{-\epsilon h\,d_k},\qquad C_\star=\max\{n,6\beta W\},\ d_k=\min(k,M-k)+1.$$
--
--   This is Eq. (28) in the proof of Proposition 8.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Proposition 8, Eq. (28)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem log_combination_bound {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (M : ℕ) (hM : 2 ≤ M)
    (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) (hε : stepSize β M * h ≤ 2) :
    ‖logCombination B h β M S k‖ ≤
      64 * cStar B β / (stepSize β M * h) *
        Real.exp (-stepSize β M * h * layerDistance M k) := by sorry
end LeeYangGap.SpectralGap
