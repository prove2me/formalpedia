-- Prove2me | Theorems.hex_ca.hex_81.Thm_FoundationsML_MultiClass_adaboost_mr_binary_alpha_printed
-- name    : FoundationsML.MultiClass.adaboost_mr_binary_alpha_printed
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:47.681051+00:00
-- url     : https://prove2.me/theorems/ca818d4c-9403-5257-968b-1a499fc577de
-- title:
--   AdaBoost.MR with $\pm1$ hypotheses, Eqs. (22)–(24) as printed: $\alpha=\frac12\ln(W_+/W_-)$ gives $Z=W_0+2\sqrt{W_-W_+}$
-- statement:
--   This is the step-size claim for AdaBoost.MR with $\{-1,+1\}$-valued weak hypotheses, **exactly as printed** in Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 22, Eqs. (22)–(24). The claim is false as printed; this theorem records it so that it can be disproved. The corrected version is `adaboost_mr_binary_alpha_choice`.
--
--   **Setting.**
--
--   - There are $m$ examples with label sets $Y_i\subseteq\{1,\dots,k\}$.
--   - $D$ is a distribution on triples $(i,\ell_0,\ell_1)$ supported on crucial pairs $\ell_0\notin Y_i$, $\ell_1\in Y_i$.
--   - The weak hypothesis takes values $h(x_i,\ell)\in\{-1,+1\}$.
--   - The AdaBoost.MR normalization factor is
--   $$Z(\alpha)=\sum_{i,\ell_0,\ell_1}D(i,\ell_0,\ell_1)\exp\big(\tfrac12\alpha(h(x_i,\ell_0)-h(x_i,\ell_1))\big).$$
--   - Eq. (23) defines
--   $$W_b=\sum_{i,\ell_0,\ell_1}D(i,\ell_0,\ell_1)\,[\![h(x_i,\ell_0)-h(x_i,\ell_1)=2b]\!].$$
--
--   **Printed claim.** If $W_{+1},W_{-1}>0$ and
--   $$\alpha=\tfrac12\ln\frac{W_{+1}}{W_{-1}}\tag{22}$$
--   then
--   $$Z(\alpha)=W_0+2\sqrt{W_{-1}W_{+1}}.\tag{24}$$
--
--   Since $Z(\alpha)=W_0+W_{+1}e^{\alpha}+W_{-1}e^{-\alpha}$, the printed $\alpha$ gives
--   $$Z=W_0+\frac{W_{+1}^{3/2}}{W_{-1}^{1/2}}+\frac{W_{-1}^{3/2}}{W_{+1}^{1/2}}.$$
--   This equals (24) only when $W_{+1}=W_{-1}$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 22, Section 9, Eqs. (22)-(24) (with Figure 4 update and Section 3.3); formalized exactly as printed

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mr_binary_alpha_printed (m k : ℕ) (Y : Fin m → Finset (Fin k))
    (D : Fin m → Fin k → Fin k → ℝ) (h : Fin m → Fin k → ℝ)
    (hh : ∀ i l, h i l = 1 ∨ h i l = -1) (hD : ∀ i l0 l1, 0 ≤ D i l0 l1)
    (hsupp : ∀ i l0 l1, D i l0 l1 ≠ 0 → l0 ∉ Y i ∧ l1 ∈ Y i)
    (hsum : ∑ i, ∑ l0, ∑ l1, D i l0 l1 = 1)
    (W : ℝ → ℝ)
    (hW : ∀ b, W b = ∑ i, ∑ l0, ∑ l1, if h i l0 - h i l1 = 2 * b then D i l0 l1 else 0)
    (hWp : 0 < W 1) (hWm : 0 < W (-1)) :
    ∑ i, ∑ l0, ∑ l1, D i l0 l1 *
        Real.exp (1 / 2 * (1 / 2 * Real.log (W 1 / W (-1))) * (h i l0 - h i l1)) =
      W 0 + 2 * Real.sqrt (W (-1) * W 1) := by sorry

end FoundationsML.MultiClass
