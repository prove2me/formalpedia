-- Prove2me | Theorems.hex_9d.hex_b3.Thm_SPGT_S16_crst_16_2_claim3
-- name    : SPGT.S16.crst_16_2_claim3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:16:46.529538+00:00
-- url     : https://prove2.me/theorems/9db36898-a7ad-58b2-b5f8-3bd49cb9c67c
-- title:
--   CRST 16.2, claim (3): $X_1$ cannot contain vertices of opposite wheel-parity
-- statement:
--   Let $G \in \mathcal F_6$ and let $(C, Y)$ be a wheel in $G$: $C$ is a hole of length $n \ge 6$, $Y$ is a nonempty anticonnected set disjoint from $V(C)$, and $C$ has two disjoint $Y$-complete edges. Let $x_1, x_2 \in V(C)$ be nonadjacent vertices of opposite wheel-parity, and let
--
--   $$P = x_1 \text{-} f_1 \text{-} \cdots \text{-} f_k \text{-} x_2 \qquad (k \ge 2)$$
--
--   be an induced path whose interior $F = \{f_1, \dots, f_k\}$ is disjoint from $V(C) \cup Y$ and contains no $Y$-complete vertex. Write $X_1$ for the set of attachments in $C$ of $F \setminus \{f_k\}$ and $X_2$ for that of $F \setminus \{f_1\}$.
--
--   Suppose that the members of $X_2$ either all have the same wheel-parity or are pairwise adjacent, and that the members of $X_1$ are pairwise adjacent. Then $X_1$ does not contain two vertices of opposite wheel-parity:
--
--   $$\neg\,\exists\, u, w \in X_1 \text{ of opposite wheel-parity}.$$
--
--   This is claim (3) of the proof of 16.2, which also uses claim (2) (that $X_1$ and $X_2$ cannot both contain vertices of opposite wheel-parity). Together with its mirror image it shows that, for a minimal $F$, all of $X_1$ has the wheel-parity of $x_1$ and all of $X_2$ has the wheel-parity of $x_2$.
--
--   **Formalization Note** The conclusion is stated as `False` under the extra hypothesis that such $u, w$ exist; $F \setminus \{f_k\}$ is `fs.dropLast` and $F \setminus \{f_1\}$ is `fs.tail`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02 , pp. 170-171, proof of 16.2, claims (2) and (3)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel

open StrongPerfectGraph.Main SPGT

namespace SPGT.S16

theorem crst_16_2_claim3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F6 G) (cl : List V) (Y : Set V) (hW : IsWheel G cl Y)
    (x1 x2 : V) (fs : List V) (hx1 : x1 ∈ cl) (hx2 : x2 ∈ cl) (hx12 : ¬ G.Adj x1 x2)
    (hpar : ¬ SameWheelParity G cl Y x1 x2)
    (hP : IsInducedPath G (x1 :: fs ++ [x2])) (hk : 2 ≤ fs.length)
    (hfC : ∀ f ∈ fs, f ∉ cl) (hfY : ∀ f ∈ fs, f ∉ Y) (hfn : ∀ f ∈ fs, ¬ IsCompleteTo G f Y)
    (hX1 : ∀ u ∈ cl, ∀ w ∈ cl, (∃ f ∈ fs.dropLast, G.Adj f u) → (∃ f ∈ fs.dropLast, G.Adj f w) →
              u ≠ w → G.Adj u w)
    (hX1o : ∃ u ∈ cl, ∃ w ∈ cl, (∃ f ∈ fs.dropLast, G.Adj f u) ∧ (∃ f ∈ fs.dropLast, G.Adj f w) ∧
              ¬ SameWheelParity G cl Y u w)
    (hX2 : (∀ u ∈ cl, ∀ w ∈ cl, (∃ f ∈ fs.tail, G.Adj f u) → (∃ f ∈ fs.tail, G.Adj f w) →
              SameWheelParity G cl Y u w) ∨
           (∀ u ∈ cl, ∀ w ∈ cl, (∃ f ∈ fs.tail, G.Adj f u) → (∃ f ∈ fs.tail, G.Adj f w) →
              u ≠ w → G.Adj u w)) :
    False := by sorry

end SPGT.S16
