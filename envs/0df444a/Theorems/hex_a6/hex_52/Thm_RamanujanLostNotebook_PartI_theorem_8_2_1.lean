-- Prove2me | Theorems.hex_a6.hex_52.Thm_RamanujanLostNotebook_PartI_theorem_8_2_1
-- name    : RamanujanLostNotebook.PartI.theorem_8_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:04:45.153018+00:00
-- url     : https://prove2.me/theorems/a652ba07-f72f-4a44-8a81-6bd1a4589f78
-- title:
--   Three unmodified quotient limits
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. The continuants have P_0=0,P_1=1,Q_0=Q_1=1, and T_N=(1+q^(N-1))*T_(N-1)-T_(N-2) for N>=2, for T=P,Q at a=0; at N>=2 the modified T_N(a) is T_N(0)+a*T_(N-1)(0). For |q|<1, primitive w and epsilon in {-1,0,1}, write R=(w^2q;q)_infinity/(wq;q)_infinity. If R-w^(epsilon-1) is nonzero, Q_(3v+epsilon+1)(0) is eventually nonzero and the corresponding quotient converges to -w^2*(R-w^(epsilon+1))/(R-w^(epsilon-1))*(q^2;q^3)_infinity/(q;q^3)_infinity. Differs from the printed source: the quotient is stated only when its limiting denominator is nonzero; eventual finite-denominator nonvanishing is concluded. At q=0, epsilon=1 the denominator limit is zero and the approximants have a pole, so the omitted condition is necessary for a finite complex limit. This restriction is ours. The independent pre-compile audit confirms the q=0, epsilon=1 pole and the regular-locus statement, with maximum regular-case residual 2.07e-89 at 90-digit precision, numerical evidence, not a proof. Differs from the printed source: the print fixes w=e^{2πi/3}; we state both primitive cube roots, the second following by complex conjugation.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the quotient is stated only when its limiting denominator is nonzero; eventual finite-denominator nonvanishing is concluded. At q=0, epsilon=1 the denominator limit is zero and the approximants have a pole, so the omitted condition is necessary for a finite complex limit. This restriction is ours. The independent pre-compile audit confirms the q=0, epsilon=1 pole and the regular-locus statement, with maximum regular-case residual 2.07e-89 at 90-digit precision, numerical evidence, not a proof. Differs from the printed source: the print fixes w=e^{2πi/3}; we state both primitive cube roots, the second following by complex conjugation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Theorem 8.2.1, p. 208.

import Mathlib
import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem theorem_8_2_1 (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) (hregular : qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon - 1) ≠ 0) :
    (∀ᶠ v : ℕ in Filter.atTop, ch08Q q 0 (3 * (v : ℤ) + epsilon + 1).toNat ≠ 0) ∧
    Filter.Tendsto (fun v : ℕ => ch08P q 0 (3 * (v : ℤ) + epsilon + 1).toNat / ch08Q q 0 (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds (-w ^ 2 * (qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon + 1)) /
        (qPochInf (w ^ 2 * q) q / qPochInf (w * q) q - w ^ (epsilon - 1)) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by sorry
end RamanujanLostNotebook.PartI
