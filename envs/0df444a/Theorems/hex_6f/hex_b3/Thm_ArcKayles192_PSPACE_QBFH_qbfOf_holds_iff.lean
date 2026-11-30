-- Prove2me | Theorems.hex_6f.hex_b3.Thm_ArcKayles192_PSPACE_QBFH_qbfOf_holds_iff
-- name    : ArcKayles192.PSPACE.QBFH.qbfOf_holds_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:05:47.565292+00:00
-- url     : https://prove2.me/theorems/6fb3062d-26d1-5d0a-93a0-7725f508d21a
-- title:
--   Semantics of the Savitch QBF: true iff $C^{2^K}(X)=Y$
-- statement:
--   **Semantics of the Savitch QBF.** Let $C$ be a valid circuit with $N$ inputs and $N$ outputs, $X,Y\in\{0,1\}^N$ and $K\in\mathbb N$. The CNF QBF $\mathrm{qbfOf}(N,K,C,X,Y)$ has the prefix
--
--   $$\exists U_0V_0\;\exists Z_1\forall b_1\exists U_1V_1\cdots\exists Z_K\forall b_K\exists U_KV_K\;\exists g .$$
--
--   Its matrix consists of the unit clauses $U_0=X$, $V_0=Y$, the multiplexer clauses $(U_i,V_i)=(U_{i-1},Z_i)$ if $b_i=0$ and $(Z_i,V_{i-1})$ if $b_i=1$, the Tseitin clauses of $C$ on $U_K$, and the clauses $V_K=C(U_K)$. This QBF is true iff
--
--   $$C^{2^K}(X)=Y.$$
--
--   By downward induction on the level $i$, the subgame from level $i$ given $(U_{i-1},V_{i-1})=(a,c)$ is won by $\exists$ iff $c=C^{2^{K-i+1}}(a)$.
-- source:
--   Standard Savitch / Stockmeyer–Meyer reduction from polynomial space to QBF; used for the PSPACE-hardness of Pos CNF cited in Bonnet, Arc Kayles is PSPACE-complete (STOC 2027 #192), §2.2 p.4 ([13] Schaefer 1978)

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

namespace ArcKayles192.PSPACE.QBFH
open AMRangeAvoid.Characterization MDPComplexity.PartiallyObserved

theorem qbfOf_holds_iff (N K : ℕ) (C : Circuit) (X Y : List Bool) (hv : C.valid = true)
    (hin : C.inputs = N) (hout : C.outputs.length = N) (hX : X.length = N) (hY : Y.length = N) :
    (qbfOf N K C X Y).φ.holds ↔ C.eval^[2 ^ K] X = Y := by sorry

end ArcKayles192.PSPACE.QBFH
