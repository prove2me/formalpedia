-- Prove2me | Theorems.hex_bc.hex_21.Thm_RamanujanLostNotebook_PartI_equation_8_2_23
-- name    : RamanujanLostNotebook.PartI.equation_8_2_23
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:03:25.408407+00:00
-- url     : https://prove2.me/theorems/bc21a825-cb68-4a94-8e0e-e3fc47b01f23
-- title:
--   Signed modified denominator limit
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. The continuants have P_0=0,P_1=1,Q_0=Q_1=1, and T_N=(1+q^(N-1))*T_(N-1)-T_(N-2) for N>=2, for T=P,Q at a=0; at N>=2 the modified T_N(a) is T_N(0)+a*T_(N-1)(0). Put A=(w^2*q;q)_infinity, B=(w*q;q)_infinity, C=(q^2;q^3)_infinity, D=(q;q^3)_infinity. For |q|<1, primitive w, every complex a and epsilon in {-1,0,1}, (-1)^v*Q_(3v+epsilon+1)(a) tends to (-w)^(epsilon+1)*(1-w^2)*((1-aw^2)*A-(1-aw)*w^(epsilon-1)*B)*D/3. These are the separate numerator/denominator limits in the manuscript addendum. Differs from the printed source: the Omega presentation is multiplied out, cancelling its common (1-aw)*(wq;q)_infinity denominator before evaluation. This preserves the continuant formula at a=w^2, where printed Omega itself is undefined. The algebraic extension is ours; no convergence premise is added. The independent pre-compile audit confirms the cleared formula, including a=w^2: maximum continuant residual 1.78e-90 at 90-digit precision; the printed and cleared forms differ by at most 5.49e-91 where both exist. This is numerical evidence, not a proof. Differs from the printed source: the print fixes w=e^{2πi/3}; we state both primitive cube roots, the second following by complex conjugation.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the Omega presentation is multiplied out, cancelling its common (1-aw)*(wq;q)_infinity denominator before evaluation. This preserves the continuant formula at a=w^2, where printed Omega itself is undefined. The algebraic extension is ours; no convergence premise is added. The independent pre-compile audit confirms the cleared formula, including a=w^2: maximum continuant residual 1.78e-90 at 90-digit precision; the printed and cleared forms differ by at most 5.49e-91 where both exist. This is numerical evidence, not a proof. Differs from the printed source: the print fixes w=e^{2πi/3}; we state both primitive cube roots, the second following by complex conjugation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Theorem (8.2.23), p. 210, eq. (8.2.23).

import Mathlib
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem equation_8_2_23 (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (a : ℂ) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1) :
    Filter.Tendsto (fun v : ℕ => (-1 : ℂ) ^ v * ch08Q q a (3 * (v : ℤ) + epsilon + 1).toNat)
      Filter.atTop (nhds ((1 / 3 : ℂ) * (-w) ^ (epsilon + 1) * (1 - w ^ 2) * ((1 - a * w ^ 2) * qPochInf (w ^ 2 * q) q - (1 - a * w) * w ^ (epsilon - 1) * qPochInf (w * q) q) * qPochInf q (q ^ 3))) := by sorry
end RamanujanLostNotebook.PartI
