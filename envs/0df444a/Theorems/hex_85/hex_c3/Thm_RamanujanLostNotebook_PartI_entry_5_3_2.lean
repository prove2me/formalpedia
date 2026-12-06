-- Prove2me | Theorems.hex_85.hex_c3.Thm_RamanujanLostNotebook_PartI_entry_5_3_2
-- name    : RamanujanLostNotebook.PartI.entry_5_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:04:47.422667+00:00
-- url     : https://prove2.me/theorems/85c3b642-2961-402c-9fe2-63b89df9f40a
-- title:
--   Periodic fraction and its continued positive root
-- statement:
--   Differs from the printed source: The positive sign in (5.3.9) is interpreted as analytic continuation from (a,λ)=(0,0), represented by a continuous root along (ta,tλ). It is not always the principal complex square root: at n=10,a=0.24i,q=1,λ=0.1 the principal-root value differs from the approximant limit by more than 10. At λ=0 we retain the linear equation and avoid the printed division by 2λ. This branch and endpoint clarification is ours; the numerical counterexample is evidence, not a proof.
--   Define [u,v]q by [u,0]q=1, [0,v+1]q=0 and [u+1,v+1]q=[u,v]q+q^(v+1)[u,v+1]q; put A_n(a)=sum_{j=0}^{floor((n+1)/2)} a^j q^(j^2)[n-j+1,j]q for n≥0, A_-1=1, A_-2=0. For b₀+K(c_j/b_j), canonical continuants have P_-1=1,P_0=b₀,Q_-1=0,Q_0=1 and P_n=b_n P_(n-1)+c_n P_(n-2), Q_n=b_n Q_(n-1)+c_n Q_(n-2), n≥1. Indices start at 1. The unfolded ε fraction has b₀=0, denominators 1, and numerators 1 followed by the repeating block (aq,aq²,…,aqⁿ,λ). Let n≥1, |a|,|λ|<1/4 and |q|≤1. Put Y=Aₙ(a)+λAₙ₋₂(aq) and c=(−a)ⁿq^(n(n+1)/2). The unfolded fraction ε has nonzero canonical denominators and converges to (Aₙ₋₂(aq)+Z)/Aₙ₋₁(a), where λZ²+YZ=c and Aₙ₋₁(a)≠0. Its positive sign is specified by a continuous square root s(t) of Y(n,ta,q,tλ)²+4tλ(−ta)ⁿq^(n(n+1)/2), for 0≤t≤1, with s(0)=1 and 2λZ=−Y+s(1). This also includes λ=0.
--
--   **Discrepancy from the printed source.** The positive sign in (5.3.9) is interpreted as analytic continuation from (a,λ)=(0,0), represented by a continuous root along (ta,tλ). It is not always the principal complex square root: at n=10,a=0.24i,q=1,λ=0.1 the principal-root value differs from the approximant limit by more than 10. At λ=0 we retain the linear equation and avoid the printed division by 2λ. This branch and endpoint clarification is ours; the numerical counterexample is evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.3.2, p. 135, eq. (5.3.5), (5.3.8)–(5.3.9).

import Mathlib
import Definitions.hex_24.hex_de.Def_RamanujanLostNotebook_PartI_ch05_ch05A
import Definitions.hex_dc.hex_54.Def_RamanujanLostNotebook_PartI_ch05_ch05AInt
import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_7f.hex_28.Def_RamanujanLostNotebook_PartI_ch05_ch05EpsNumer
import Definitions.hex_e1.hex_a6.Def_RamanujanLostNotebook_PartI_ch05_ch05Gaussian
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_3f.hex_f2.Def_RamanujanLostNotebook_PartI_ch05_ch05Y
open Filter Topology

namespace RamanujanLostNotebook.PartI
theorem entry_5_3_2 (n : ℕ) (hn : 0 < n) (a q lam : ℂ)
    (ha : ‖a‖ < (1 / 4 : ℝ)) (hl : ‖lam‖ < (1 / 4 : ℝ)) (hq : ‖q‖ ≤ 1) :
    ch05AInt a q ((n : ℤ) - 1) ≠ 0 ∧
    (∀ N : ℕ, ch05Q 0 (ch05EpsNumer n a q lam) (fun _ => 1) N ≠ 0) ∧
    ∃ (Z : ℂ) (s : ℝ → ℂ),
      ContinuousOn s (Set.Icc 0 1) ∧ s 0 = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        s t ^ 2 = ch05Y n ((t : ℂ) * a) q ((t : ℂ) * lam) ^ 2 +
          4 * (t : ℂ) * lam * (-((t : ℂ) * a)) ^ n * q ^ (n * (n + 1) / 2)) ∧
      2 * lam * Z = -ch05Y n a q lam + s 1 ∧
      lam * Z ^ 2 + ch05Y n a q lam * Z = (-a) ^ n * q ^ (n * (n + 1) / 2) ∧
      Tendsto (fun N : ℕ => ch05P 0 (ch05EpsNumer n a q lam) (fun _ => 1) N /
        ch05Q 0 (ch05EpsNumer n a q lam) (fun _ => 1) N) atTop
        (𝓝 ((ch05AInt (a * q) q ((n : ℤ) - 2) + Z) /
          ch05AInt a q ((n : ℤ) - 1))) := by sorry
end RamanujanLostNotebook.PartI
