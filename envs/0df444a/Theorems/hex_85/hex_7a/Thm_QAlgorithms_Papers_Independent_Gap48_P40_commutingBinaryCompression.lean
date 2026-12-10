-- Prove2me | Theorems.hex_85.hex_7a.Thm_QAlgorithms_Papers_Independent_Gap48_P40_commutingBinaryCompression
-- name    : QAlgorithms.Papers.Independent.Gap48.P40.commutingBinaryCompression
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-10T19:28:03.527666+00:00
-- url     : https://prove2.me/theorems/857ae41f-1c3e-51dc-9617-b00bc0567e8e
-- title:
--   Binary compression of a commuting pair at its normalized norm distance
-- statement:
--   Let $\rho$ and $\sigma$ be commuting density matrices on $\mathbb C^d$, where $d\ge2$. Let $N$ be a unitarily invariant norm, put $F=\operatorname{diag}(1,-1,0,\ldots)$, and suppose their normalized distance $x=N(\rho-\sigma)/N(F)$ satisfies $0<x<1$. There are binary distributions with probabilities $r+x$ and $r$ for the first outcome, where $0\le r\le 1-x$, such that
--   $$D\big((r+x,1-r-x)\,\|\,(r,1-r)\big)\le D(\rho\|\sigma).$$
--   Here $D$ uses natural logarithms and equals $+\infty$ when support containment fails.
--
--   In a common eigenbasis, let $v$ be the sum of the positive differences of the two probability vectors. The normalized positive and negative parts are states, so the maximal state-distance bound gives $x\le v$. Accepting each positive-difference coordinate with probability $x/v$ produces the required binary gap. The log-sum inequality bounds the relative entropy of these outputs.
-- source:
--   K. M. R. Audenaert and J. Eisert, Continuity bounds on the quantum relative entropy, https://arxiv.org/pdf/quant-ph/0503218v3, §VI, pp. 7–8, sign partition and binary reduction between Eq. (30) and Theorem 4. The stated inequality implements this reduction by a binary stochastic map.

import Definitions.hex_4a.hex_be.Def_QAlgorithms_Papers_Independent_Gap48_P40

open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy)
open QAlgorithms.Papers.Independent.Information100.P50 (IsUINorm)
open QAlgorithms.Papers.Independent.Information100.P44 (Mat)

namespace QAlgorithms.Papers.Independent.Gap48.P40

theorem commutingBinaryCompression {d : ℕ} (hd : 2 ≤ d)
    (N : Mat d → ℝ) (hN : IsUINorm N)
    (rho sigma : Mat d) (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (hcomm : rho * sigma = sigma * rho) (x : ℝ)
    (hx : x = rescaled N (rho - sigma)) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r + x ≤ 1 ∧
      relativeEntropy
        (Matrix.diagonal ![((r + x : ℝ) : ℂ), ((1 - r - x : ℝ) : ℂ)])
        (Matrix.diagonal ![(r : ℂ), ((1 - r : ℝ) : ℂ)]) ≤
        relativeEntropy rho sigma := by sorry

end QAlgorithms.Papers.Independent.Gap48.P40
