-- Prove2me | Theorems.hex_91.hex_13.Thm_SPGT_S16_optimal_bsp
-- name    : SPGT.S16.optimal_bsp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:46:06.059729+00:00
-- url     : https://prove2.me/theorems/91138c35-69cd-5d88-ad56-2ff91fa6aeda
-- title:
--   CRST 16.3, conclusion: an optimal odd wheel yields a balanced skew partition
-- statement:
--   Let $G\in F_6$. Call an odd wheel $(C,Y)$ **optimal** if $|Y|$ is maximum over all odd wheels of $G$, and, subject to this, the number of $Y$-complete edges of $C$ is minimum. Let $(C,Y)$ be an optimal odd wheel, and suppose that no vertex $v\in V(G)\setminus(V(C)\cup Y)$ that is not $Y$-complete has two distinct nonadjacent neighbours in $C$ of opposite wheel-parity (claim (1) of the proof of 16.3). Then $G$ admits a balanced skew partition.
--
--   This is the part of the proof of Theorem 16.3 after claim (1); it uses 15.2 and 16.2.
--
--   **Formalization Note.** The rim $C$ is a cyclically listed hole; positions are read modulo $|C|$, `RimEdgeComplete`, `arcCount`, `SameWheelParity` and `IsWheel` are from the definition file `SPGT_S16_Wheel`, and $F_6$, odd wheels are from `SPGT_Core`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, §16, pp. 173–174, proof of 16.3 after claim (1)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem optimal_bsp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V)
    (hopt : IsOddWheel G cl Y ∧ ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' →
      Y'.ncard ≤ Y.ncard ∧ (Y'.ncard = Y.ncard →
        arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y' 0 cl'.length))
    (hclaim : ∀ v, v ∉ cl → v ∉ Y → ¬ IsCompleteTo G v Y → ∀ u ∈ cl, ∀ w ∈ cl,
      G.Adj v u → G.Adj v w → u ≠ w → ¬ G.Adj u w → SameWheelParity G cl Y u w) :
    AdmitsBalancedSkewPartition G := by sorry

end SPGT.S16
