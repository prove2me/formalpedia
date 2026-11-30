-- Prove2me | Theorems.hex_77.hex_87.Thm_AgnosticTNS_Aux_R617_log_depth_copy_bound
-- name    : AgnosticTNS.Aux.R617.log_depth_copy_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:01.668132+00:00
-- url     : https://prove2.me/theorems/77879efa-2d66-527c-986e-6289d5407de6
-- title:
--   Copy bound of the log-depth MPS learner after substitution, (6.45)/(A.38)
-- statement:
--   This is the computation behind the copy bound (6.45) in Remark 6.17 of Caro–McHugh–Strelchuk (logarithmic-depth variant of the MPS reduction), combined with the conversion (A.36)$\to$(A.38) of Remark A.3.
--
--   The logarithmic-depth learner of [LCH25] uses $N_{\mathrm{LCH}}(\alpha,\delta)=O\!\bigl(\chi^6d^4n^3\log(n/\delta)/((\log_d\chi)^3\alpha^4)\bigr)$ copies for target infidelity $\alpha$, see (A.36). By (A.37), trace-norm error $\epsilon$ corresponds to $\alpha=\epsilon^2/4$. In the reduction of Theorem 6.16 it is invoked with bond dimension $\chi_c=\chi^c$. For $d\ge2$, $\chi>1$, $c,n\in\mathbb N$, $\epsilon>0$ and any $\mathcal L$ (standing for $\log(n/\delta)$),
--   $$
--   \frac{(\chi^c)^6\,d^4\,n^3\,\mathcal L}{(\log_d\chi^c)^3\,(\epsilon^2/4)^4}
--   \;=\;256\cdot\frac{d^4\,\chi^{6c}\,n^3\,\mathcal L}{(c\log_d\chi)^3\,\epsilon^8},
--   $$
--   which is (6.45) up to the absolute constant. With $c=1$ this is (A.38).
--
--   **Formalization Note** $\log_d$ is `Real.logb d`; the identity also holds (both sides $0$) in the degenerate case $c=0$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 6.17, Eq. (6.45), p.59; Remark A.3, Eqs. (A.36)-(A.38), p.70

import Mathlib

namespace AgnosticTNS.Aux.R617

theorem log_depth_copy_bound (d χ c n : ℕ) (hd : 2 ≤ d) (hχ : 1 < χ) (L ε : ℝ) (hε : 0 < ε) :
    ((χ : ℝ) ^ c) ^ 6 * (d : ℝ) ^ 4 * (n : ℝ) ^ 3 * L /
        ((Real.logb d ((χ : ℝ) ^ c)) ^ 3 * (ε ^ 2 / 4) ^ 4) =
      256 * ((d : ℝ) ^ 4 * (χ : ℝ) ^ (6 * c) * (n : ℝ) ^ 3 * L /
        (((c : ℝ) * Real.logb d χ) ^ 3 * ε ^ 8)) := by sorry

end AgnosticTNS.Aux.R617
