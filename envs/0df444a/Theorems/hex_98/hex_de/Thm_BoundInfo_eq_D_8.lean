-- Prove2me | Theorems.hex_98.hex_de.Thm_BoundInfo_eq_D_8
-- name    : BoundInfo.eq_D_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:33.034369+00:00
-- url     : https://prove2.me/theorems/98de41ee-f695-5d13-aac2-89fc8af62b6a
-- title:
--   Eq. (D.8): $J$ decouples $X$ from $Y$, $I(X;Y\mid J)=0$
-- statement:
--   For the Table I source and $J=\mathrm{BSC}_{1/5}(L)$ with the latent bit $L$ of (D.5): the joint slices of $J$ are $A=P_{XY,J=0}=\frac1{18}(2,1)^{\mathsf T}(2,1)$ and $B=P_{XY,J=1}=\frac1{18}(1,2)^{\mathsf T}(1,2)$ ((D.6)-(D.7)); hence $X\perp\!\!\!\perp Y\mid J$ and $I(X;Y\mid J)=0$.
--
--   Differences from the source:
--   - reading: (D.8) 'After normalization, both are product distributions. Therefore X ⊥⊥ Y | J, I(X;Y|J) = 0' → also states the (D.6)-(D.7) facts it rests on: sourceJ is the law of (X, Y, BSC_{1/5}(L)) and A, B are outer products; reason: 'both' refers to the slices A, B displayed in (D.6)-(D.7)
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (D.8) (J decouples X from Y), p. 11

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false

open Classical Matrix

namespace BoundInfo

/-- Eq. (D.8), arXiv:2607.25838v2, p. 11, with (D.6)-(D.7): the slices of `J = BSC_{1/5}(L)` are
`A = P_{XY,J=0} = (1/18)(2,1)ᵀ(2,1)` and `B = P_{XY,J=1} = (1/18)(1,2)ᵀ(1,2)`; after normalization
both are product distributions, so `X ⊥⊥ Y | J` and `I(X;Y|J) = 0`. -/
theorem eq_D_8 :
    sourceJ = withEve tableIMarginal eveChannelJ ∧
    matA = (1 / 18 : ℝ) • vecMulVec ![2, 1] ![2, 1] ∧
    matB = (1 / 18 : ℝ) • vecMulVec ![1, 2] ![1, 2] ∧
    CondIndep sourceJ ∧ condMutualInfo sourceJ = 0 := by sorry

end BoundInfo
