-- Prove2me | Theorems.hex_7f.hex_06.Thm_LeeYangGap_SpectralGap_trotterConnected_eq_moments
-- name    : LeeYangGap.SpectralGap.trotterConnected_eq_moments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:48.774433+00:00
-- url     : https://prove2.me/theorems/7f06fede-8598-4da3-a96d-a3bc35160283
-- title:
--   Trotterized correlator as a difference of moments
-- statement:
--   With $S_\epsilon=Le^{\epsilon hF}L^\dagger$, $S^{(S)}_\epsilon=Le^{\epsilon hF}Z_SL^\dagger$ and $\widetilde Z_S=LZ_SL^{-1}$, one has $S^{(S)}_\epsilon=\widetilde Z_SS_\epsilon$, hence for $1\le k\le M-1$ the Trotterized correlation function of Eq. (12) satisfies
--   $$f_{S,\epsilon}(k)=G_{2,\epsilon}(k)-G_{1,\epsilon}^2,\qquad G_{1,\epsilon}=\frac{\operatorname{Tr}(\widetilde Z_SS_\epsilon^M)}{\operatorname{Tr}S_\epsilon^M},\ G_{2,\epsilon}(k)=\frac{\operatorname{Tr}(\widetilde Z_SS_\epsilon^k\widetilde Z_SS_\epsilon^{M-k})}{\operatorname{Tr}S_\epsilon^M}.$$
--
--   This is the decomposition Eq. (77)-(78) of Appendix B.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Appendix B, Eqs. (77)-(78)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem trotterConnected_eq_moments {n : ℕ} (B : System n) (h β : ℝ) (M : ℕ)
    (S : Finset (Fin n)) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) :
    trotterConnected B h β M S k =
      trotterMomentTwo B h β M S k - (trotterMomentOne B h β M S) ^ 2 := by sorry
end LeeYangGap.SpectralGap
