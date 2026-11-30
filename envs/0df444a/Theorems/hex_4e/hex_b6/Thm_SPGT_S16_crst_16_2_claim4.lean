-- Prove2me | Theorems.hex_4e.hex_b6.Thm_SPGT_S16_crst_16_2_claim4
-- name    : SPGT.S16.crst_16_2_claim4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:16:49.89324+00:00
-- url     : https://prove2.me/theorems/4eb6efb8-c19c-4c00-bf54-7171884ff0a2
-- title:
--   CRST 16.2, claim (4): one end of the path has a single neighbour on the rim
-- statement:
--   Let $G \in \mathcal F_6$ and let $(C, Y)$ be a wheel in $G$: $C$ is a hole of length $n \ge 6$, $Y$ is a nonempty anticonnected set disjoint from $V(C)$, and $C$ has two disjoint $Y$-complete edges. Let $x_1, x_2 \in V(C)$ be nonadjacent vertices of opposite wheel-parity, and let
--
--   $$P = x_1 \text{-} f_1 \text{-} \cdots \text{-} f_k \text{-} x_2 \qquad (k \ge 2)$$
--
--   be an induced path whose interior $F = \{f_1, \dots, f_k\}$ is disjoint from $V(C) \cup Y$ and contains no $Y$-complete vertex. Write $X_1$ for the set of attachments in $C$ of $F \setminus \{f_k\}$ and $X_2$ for that of $F \setminus \{f_1\}$.
--
--   Suppose that every neighbour of $f_1$ in $C$ has the wheel-parity of $x_1$, every neighbour of $f_k$ in $C$ has the wheel-parity of $x_2$, and $f_2, \dots, f_{k-1}$ have no neighbours in $C$. Then
--
--   $$N(f_1) \cap V(C) = \{x_1\} \quad\text{or}\quad N(f_k) \cap V(C) = \{x_2\}.$$
--
--   This is claim (4) of the proof of 16.2.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02 , pp. 171-172, proof of 16.2, claim (4)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_2_claim4 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y)
    (x1 x2 : V) (fs : List V) (hx1 : x1 ∈ cl) (hx2 : x2 ∈ cl) (hx12 : ¬ G.Adj x1 x2)
    (hpar : ¬ SameWheelParity G cl Y x1 x2)
    (hP : IsInducedPath G (x1 :: fs ++ [x2])) (hk : 2 ≤ fs.length)
    (hfC : ∀ f ∈ fs, f ∉ cl) (hfY : ∀ f ∈ fs, f ∉ Y) (hfn : ∀ f ∈ fs, ¬ IsCompleteTo G f Y)
    (f1 fk : V) (hf1 : fs.head? = some f1) (hfk : fs.getLast? = some fk)
    (hA1 : ∀ u ∈ cl, G.Adj f1 u → SameWheelParity G cl Y u x1)
    (hA2 : ∀ u ∈ cl, G.Adj fk u → SameWheelParity G cl Y u x2)
    (hint : ∀ i f, 1 ≤ i → i + 1 < fs.length → fs[i]? = some f → ∀ u ∈ cl, ¬ G.Adj f u) :
    (∀ u ∈ cl, G.Adj f1 u → u = x1) ∨ (∀ u ∈ cl, G.Adj fk u → u = x2) := by sorry

end SPGT.S16
