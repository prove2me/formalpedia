-- Prove2me | Theorems.hex_c3.hex_b8.Thm_OneHalfDeFinetti_theorem_IV_5
-- name    : OneHalfDeFinetti.theorem_IV_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:04.589257+00:00
-- url     : https://prove2.me/theorems/c3b85b4f-ec1c-5146-9ab0-03fa79ccd506
-- title:
--   Theorem IV.5: if $|\mathrm{Par}(k,d)|>d$, then $T_k(\mathcal P^k)$ is not a polytope
-- statement:
--   Let $d\ge1$ and $k$ be such that $|\mathrm{Par}(k,d)|>d$. Then $T_k(\mathcal P^k)=\{T_k(\tau):\tau\in\mathcal P^k(\mathbb C^d)\}$ is not a polytope: it is not the convex hull of any finite set of operators on $(\mathbb C^d)^{\otimes k}$.
--
--   Differences from the source:
--   - reading: polytope → convex hull of a finite set of operators; reason: Example IV.4 and Figure 2 use "polytope" so; identifying W_k with ℝ^{|Par(k,d)|} is an affine isomorphism, so the property is the same in operator space
--   - encoding: C^d, d unspecified → hypothesis 0 < d; reason: at d = 0 (k = 0) |Par(0,0)| = 1 > 0 but C^0 carries no states and the set is empty = conv ∅; only this undefined case is excluded
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
-- source:
--   arXiv:quant-ph/0602130v4, Theorem IV.5, p. 11

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
import Definitions.hex_af.hex_53.Def_OneHalfDeFinetti_Werner

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Theorem IV.5** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 11). If `|Par(k, d)| > d` (`d ≥ 1`), the set `T_k(P^k)` of twirls of states in
`P^k(ℂ^d)` is not a polytope: it is not the convex hull of any finite set of operators. -/
theorem theorem_IV_5 (k d : ℕ) (hd : 0 < d) (hPar : d < (Par k d).card) :
    ¬ ∃ S : Finset (Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ),
      twirl d k '' tensorPowMix (Fin d) k = convexHull ℝ (S : Set (Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)) := by sorry

end OneHalfDeFinetti
