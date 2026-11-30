-- Prove2me | Theorems.hex_c3.hex_21.Thm_LeeYangGap_SpectralGap_trotter_moments_sym
-- name    : LeeYangGap.SpectralGap.trotter_moments_sym
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:04.87291+00:00
-- url     : https://prove2.me/theorems/c321a505-0568-599a-ae92-12d6de3d97e4
-- title:
--   Trotter moments in symmetrized form
-- statement:
--   Let $\epsilon=\beta/M$ with $M\ge1$, $S_\epsilon=Le^{\epsilon hF}L^\dagger$, $\widetilde Z_S=LZ_SL^{-1}$ and $R=e^{\epsilon hF/2}L^\dagger Le^{\epsilon hF/2}$. Then for $0\le k\le M$,
--   $$\frac{\operatorname{Tr}(\widetilde Z_SS_\epsilon^M)}{\operatorname{Tr}S_\epsilon^M}=\frac{\operatorname{Tr}(Z_SR^M)}{\operatorname{Tr}R^M},\qquad
--   \frac{\operatorname{Tr}(\widetilde Z_SS_\epsilon^k\widetilde Z_SS_\epsilon^{M-k})}{\operatorname{Tr}S_\epsilon^M}=\frac{\operatorname{Tr}(Z_SR^kZ_SR^{M-k})}{\operatorname{Tr}R^M}.$$
--
--   This is the conjugation by $D^{-1/2}L^{-1}$ of Eqs. (82)-(83) in the proof of Lemma 16.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Appendix B, Lemma 16, Eqs. (82)-(83)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem trotter_moments_sym {n : ℕ} (B : System n) (h β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (S : Finset (Fin n)) (k : ℕ) (hk : k ≤ M) :
    trotterMomentOne B h β M S =
        Matrix.trace (zProduct S * (trotterSym B h (stepSize β M)) ^ M) /
          Matrix.trace ((trotterSym B h (stepSize β M)) ^ M) ∧
    trotterMomentTwo B h β M S k =
        Matrix.trace (zProduct S * (trotterSym B h (stepSize β M)) ^ k * zProduct S *
            (trotterSym B h (stepSize β M)) ^ (M - k)) /
          Matrix.trace ((trotterSym B h (stepSize β M)) ^ M) := by sorry
end LeeYangGap.SpectralGap
