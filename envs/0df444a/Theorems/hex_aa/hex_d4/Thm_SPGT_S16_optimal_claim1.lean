-- Prove2me | Theorems.hex_aa.hex_d4.Thm_SPGT_S16_optimal_claim1
-- name    : SPGT.S16.optimal_claim1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:46:18.531009+00:00
-- url     : https://prove2.me/theorems/aad4d12f-f317-44d7-85d2-69c2f8d0cd51
-- title:
--   CRST 16.3, claim (1): optimal odd wheels
-- statement:
--   Let $G\in F_6$. Call an odd wheel $(C,Y)$ **optimal** if $|Y|$ is maximum over all odd wheels of $G$, and, subject to this, the number of $Y$-complete edges of $C$ is minimum. Let $(C,Y)$ be an optimal odd wheel and let $v\in V(G)\setminus(V(C)\cup Y)$ be a vertex that is not $Y$-complete. Then any two distinct nonadjacent neighbours of $v$ in $C$ have the same wheel-parity.
--
--   This is statement (1) in the proof of Theorem 16.3.
--
--   **Formalization Note.** The rim $C$ is a cyclically listed hole; positions are read modulo $|C|$, `RimEdgeComplete`, `arcCount`, `SameWheelParity` and `IsWheel` are from the definition file `SPGT_S16_Wheel`, and $F_6$, odd wheels are from `SPGT_Core`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, https://doi.org/10.4007/annals.2006.164.51, §16, p. 173, proof of 16.3, claim (1)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem optimal_claim1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V)
    (hopt : IsOddWheel G cl Y ∧ ∀ (cl' : List V) (Y' : Set V), IsOddWheel G cl' Y' →
      Y'.ncard ≤ Y.ncard ∧ (Y'.ncard = Y.ncard →
        arcCount G cl Y 0 cl.length ≤ arcCount G cl' Y' 0 cl'.length))
    (v : V) (hvC : v ∉ cl) (hvY : v ∉ Y) (hvc : ¬ IsCompleteTo G v Y) (u w : V)
    (hu : u ∈ cl) (hw : w ∈ cl) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w)
    (hnadj : ¬ G.Adj u w) : SameWheelParity G cl Y u w := by sorry

end SPGT.S16
