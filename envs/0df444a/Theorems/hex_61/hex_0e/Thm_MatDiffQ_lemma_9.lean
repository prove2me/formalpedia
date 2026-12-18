-- Prove2me | Theorems.hex_61.hex_0e.Thm_MatDiffQ_lemma_9
-- name    : MatDiffQ.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:19:08.161961+00:00
-- url     : https://prove2.me/theorems/610e7620-f0f3-53c0-8cc8-4f66b7595c1a
-- title:
--   Lemma 9 — Taylor truncation Ĩ_C of I_C with K = O(log/loglog) terms
-- statement:
--   There is a universal $C_0$ such that for all $A,B,C$, $h>0$ with $h\le\min\{1/\|A\|,1/\|B\|\}$ and $\epsilon_{\rm trunc}>0$ there is $K\le C_0\ell(\|C\|h/\epsilon_{\rm trunc})/\ell(\ell(\|C\|h/\epsilon_{\rm trunc}))$ such that $\tilde I_C=\sum_{p,q=0}^K\frac{(A^\dagger)^pCB^q}{p!q!}\frac{h^{p+q+1}}{p+q+1}$ satisfies $\|I_C-\tilde I_C\|\le\epsilon_{\rm trunc}$, where $I_C=\int_0^hd\tau\,e^{(h-\tau)A^\dagger}Ce^{(h-\tau)B}$.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - encoding: h ≤ min{1/‖A‖, 1/‖B‖} → h‖A‖ ≤ 1 and h‖B‖ ≤ 1; reason: avoids 1/0 when A or B is 0; same instances
--   - encoding: I_C = ∫₀ʰ dτ e^{(h−τ)A†} C e^{(h−τ)B} → ∫₀ʰ dτ e^{τA†} C e^{τB}; reason: the substitution τ ↦ h − τ; the same matrix
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 9, p. 19

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 9** (Truncated Taylor series approximation to `I_C`; arXiv:2605.16195v1, p. 19).
There is a universal constant `C₀` such that for `h > 0` with `h ≤ min{1/‖A‖, 1/‖B‖}` and
`ϵ_trunc > 0` there is a cutoff `K ≤ C₀ ℓ(‖C‖h/ϵ_trunc)/ℓ(ℓ(‖C‖h/ϵ_trunc))` for which
`Ĩ_C = ∑_{p,q=0}^{K} (A†)^p C B^q h^{p+q+1}/(p! q! (p+q+1))` satisfies `‖I_C − Ĩ_C‖ ≤ ϵ_trunc`,
where `I_C = ∫₀ʰ dτ e^{(h−τ)A†} C e^{(h−τ)B}` and `ℓ(x) = max{1, ln x}`. -/
theorem lemma_9 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) (h ε : ℝ),
        0 < h → h * specNorm A ≤ 1 → h * specNorm B ≤ 1 → 0 < ε →
        ∃ K : ℕ, (K : ℝ) ≤ C₀ * ell (specNorm C * h / ε) / ell (ell (specNorm C * h / ε)) ∧
          specNorm (ICmat A B C h - ICtilde A B C h K) ≤ ε := by sorry

end MatDiffQ
