-- Prove2me | Theorems.hex_ca.hex_86.Thm_UnifiedStrongConverse_eq_115_corrected
-- name    : UnifiedStrongConverse.eq_115_corrected
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:43.948391+00:00
-- url     : https://prove2.me/theorems/ca86a0a9-4571-527d-ba16-4064dcc45794
-- title:
--   Eq. (115) (corrected: binomial tail in place of the false Chernoff closed form) — hockey-stick bound for the erasure channel
-- statement:
--   Let $N_p$ be the erasure channel on $\mathbb C^d$ ($d=d_A\ge2$, $p\in[0,1]$), $Q=Q(N_p)=(1-2p)_+\log d$, and consider $n$-use codes ($n\ge1$) with $|S|=|A|=d^n$, so $R=\log d$, whose channel input is maximally entangled with Schmidt rank $d^n$. With $\log\gamma=n[R+Q]/2$, the chain (93), (113)-(114) gives, for every fidelity $F$ the code achieves,
--   $$F\le\exp\Big\{-\frac n2[R-Q]\Big\}+\sum_{0\le k\le n/2-\lfloor\log\gamma/(2\log d)\rfloor}\binom nk(1-p)^{n-k}p^k .$$
--
--   Differences from the source:
--   - correction: $F\le e^{-\frac n2[R-Q]}+\exp\{-\frac n{2p}[\frac{(2p-1)_+}2+\frac R{4\log d_A}]^2\}$ (115) → the binomial tail $\sum_{k\le n/2-\lfloor\log\gamma/(2\log d)\rfloor}\binom nk(1-p)^{n-k}p^k$ in place of the Chernoff estimate; reason: the printed closed form is false: $d_A=3$, $p=0.1$, $n=100$, identity encoding (input maximally entangled, Schmidt rank $3^{100}$), decoder replacing each erased symbol by $|0\rangle$ gives $F=(0.9+0.1/9)^{100}\approx9.06\cdot10^{-5}>1.69\cdot10^{-5}\approx$ RHS; the Chernoff gap is wrong for $p<1/2$ and "$n/2-\lfloor\cdot\rfloor<np$" fails for small $n$; the paper's own (93), (113)-(114) give the stated bound (see DISPROOF.md)
--   - reading: $R$ for maximally entangled inputs of Schmidt rank $|A|=d_A^n$ → $|S|=|A|=d^n$, $R=\log d$; reason: $|A|=d_A^n$ (p. 14) and $|A|=|S|=e^{nR}$ (Sec. IV A) force $R=\log d_A$
--   - generalization: stated "for $R>Q(N)$", i.e. $p>0$ → every $p\in[0,1]$; reason: at $p=0$ the right side is $\ge1\ge F$; the chain (93), (113)-(114) does not use $R>Q$
--   - encoding: $d_A$ the input dimension → $d\ge2$; reason: nondegeneracy: $\log\gamma/(2\log d_A)$ is undefined for $d_A=1$
--   - reading: maximally entangled channel input with Schmidt rank $|A|$ → `IsMaxEntangled`: $|A|^{-1/2}\sum_ke_k\otimes f_k$ with $(e_k)$ an orthonormal basis of $A$ and $(f_k)$ orthonormal in $A'^n$; reason: the standard meaning of Schmidt rank $|A|$ with equal Schmidt coefficients
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Sec. IV D, Eqs. (113)-(115), pp. 15-16

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Eq. (115), corrected** (arXiv:1205.1712v3, Sec. IV D, pp. 15-16; the printed closed form is
false). Erasure channel `N_p` on `ℂ^d` (`d = d_A ≥ 2`, `p ∈ [0,1]`), `Q = Q(N_p) = (1−2p)_+ log d`,
`n`-use codes with `|S| = |A| = d^n` (so `R = log d`) and maximally entangled channel input of
Schmidt rank `d^n`. With `log γ = n[R + Q]/2` the paper's chain (93), (113)-(114) gives
`F ≤ exp{−(n/2)[R − Q]} + Σ_{k ≤ n/2 − ⌊log γ/(2 log d)⌋} C(n,k)(1−p)^{n−k} p^k`. -/
theorem eq_115_corrected (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (hn : 1 ≤ n) (C : QCode (d ^ n) (Fin n → Fin d) (Fin n → Option (Fin d)))
    (hC : IsMaxEntangled C.input) (F : ℝ)
    (hF : F ≤ C.fidelity (tensorPow (erasureChannel d p) n)) :
    F ≤ Real.exp (-(n / 2 * (Real.log d - erasureQ d p))) +
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤
          (n : ℝ) / 2 - ⌊(n : ℝ) * (Real.log d + erasureQ d p) / (4 * Real.log d)⌋),
        (n.choose k : ℝ) * (1 - p) ^ (n - k) * p ^ k := by sorry

end UnifiedStrongConverse
