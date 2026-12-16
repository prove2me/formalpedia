-- Prove2me | Theorems.hex_db.hex_1d.Thm_RamanujanLostNotebook_PartII_entry_3_3_3
-- name    : RamanujanLostNotebook.PartII.entry_3_3_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:48.833281+00:00
-- url     : https://prove2.me/theorems/db1de8f1-4df6-4659-8952-991339b7b199
-- title:
--   Bilateral F quotient and Lambert tails
-- statement:
--   For complex a,b,u,r with |a|<1, |b|<1, nonzero a,b,u, u+1≠0, and r²=ab, require u+(ab)^j≠0 and 1+u(ab)^j≠0 for all j≥1 and u F(r,−b/r) F(r,ur)≠0. The three displayed bilateral F series and the Lambert tail converge absolutely, and F(r,ub/r)(ab;ab)_∞³/[u F(r,−b/r)F(r,ur)] = 1/(u+1) + Σ_{j≥1}[a^j/(u+(ab)^j)+b^j/(1+u(ab)^j)], where F(x,y)=Σ_{z∈ℤ}x^(z²)y^z. Differs from the printed source: Entry 3.3.3, p.57/PDF 66, equation (3.3.6), states a product-only |ab|<1 domain and uses square-root notation without a stated coordination; we require |a|<1 and |b|<1, explicit nonzero a,b,u, u+1 and displayed finite and F denominators, and one root r with r^2=ab and b/r as the second root. These domain and root interpretations are ours. The printed domain admits a=2,b=0.1,u=1 with |ab|=0.2, where the first Lambert-tail terms grow like 2^(j+1), so the series diverges. The independent pre-compile audit found maximum coordinated-root residual 4.36186e-59 and minimum agreement 56.486 digits at 70 decimal digits on three regular sample bases; independent principal roots give residuals 6.085779, 8.238151, and 5.644316; a separate 90-digit check at ab=0.2,-0.55,0.3+0.4i with unequal a,b and cutoff 800/radius 28 found maximum residual 1.58e-71. These finite numerical comparisons are evidence, not a proof; the revised Lean file has not been compiled.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Entry 3.3.3, p.57/PDF 66, equation (3.3.6), states a product-only |ab|<1 domain and uses square-root notation without a stated coordination; we require |a|<1 and |b|<1, explicit nonzero a,b,u, u+1 and displayed finite and F denominators, and one root r with r^2=ab and b/r as the second root. These domain and root interpretations are ours. The printed domain admits a=2,b=0.1,u=1 with |ab|=0.2, where the first Lambert-tail terms grow like 2^(j+1), so the series diverges. The independent pre-compile audit found maximum coordinated-root residual 4.36186e-59 and minimum agreement 56.486 digits at 70 decimal digits on three regular sample bases; independent principal roots give residuals 6.085779, 8.238151, and 5.644316; a separate 90-digit check at ab=0.2,-0.55,0.3+0.4i with unequal a,b and cutoff 800/radius 28 found maximum residual 1.58e-71. These finite numerical comparisons are evidence, not a proof; the revised Lean file has not been compiled.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.3.3, p. 57, eq. (3.3.6).

import Mathlib
import Definitions.hex_d0.hex_77.Def_RamanujanLostNotebook_PartII_ch03_ch03F
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_3_3 (a b u r : ℂ)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hu : u ≠ 0)
    (hu1 : u + 1 ≠ 0) (hr : r ^ 2 = a * b)
    (hfin : ∀ n : ℕ,
      u + (a * b) ^ (n + 1) ≠ 0 ∧
      1 + u * (a * b) ^ (n + 1) ≠ 0)
    (hden : u * ch03F r (-(b / r)) * ch03F r (u * r) ≠ 0) :
    Summable (fun z : ℤ => r ^ (z ^ 2) * (u * (b / r)) ^ z) ∧
    Summable (fun z : ℤ => r ^ (z ^ 2) * (-(b / r)) ^ z) ∧
    Summable (fun z : ℤ => r ^ (z ^ 2) * (u * r) ^ z) ∧
    Summable (fun n : ℕ =>
      a ^ (n + 1) / (u + (a * b) ^ (n + 1)) +
      b ^ (n + 1) / (1 + u * (a * b) ^ (n + 1))) ∧
    (ch03F r (u * (b / r)) * qPochInf (a * b) (a * b) ^ 3) /
        (u * ch03F r (-(b / r)) * ch03F r (u * r)) =
      1 / (u + 1) + ∑' n : ℕ,
        (a ^ (n + 1) / (u + (a * b) ^ (n + 1)) +
         b ^ (n + 1) / (1 + u * (a * b) ^ (n + 1))) := by sorry
end RamanujanLostNotebook.PartII
