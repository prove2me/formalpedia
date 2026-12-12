-- Prove2me | Theorems.hex_bb.hex_eb.Thm_CardinalMatching_modified_market_algorithms
-- name    : CardinalMatching.modified_market_algorithms
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-12T01:11:31.053856+00:00
-- url     : https://prove2.me/theorems/bbeb8b6d-de41-51c7-8ff9-9859e8bbad78
-- title:
--   Polynomial-time construction and recovery of contracted market data in Theorem 8
-- statement:
--   The computational part of the modified-market construction can be implemented by two polynomial-time maps $F,G$ on binary strings. For every rational utility matrix $u$ of size $n\ge 1$ with entries in $[0,1]$, write $s$ for its encoding. Then $F(s)$ is a valid EF+PO instance. For **every** EF+PO answer $t$ to this instance, $G(s,t)$ encodes a rational matrix and price vector $(y,r)$ of dimension $n$ with the following properties.
--
--   * For $n\le 3$ the outputs are $y_{ij}=1/n$ and $r_j=0$.
--   * For $n\ge 4$ there is an admissible modified market with original utilities $u$, an EF+PO allocation $x$ in it, positive supporting weights and a nonnegative optimal dual $(p,q)$ as in Step 2, with maximum non-dummy budget scaled to one, such that
--   $$
--   0<\varepsilon\le \frac{1}{5n^5},\qquad y=\widehat x,\qquad r=\widehat p .
--   $$
--
--   This separates bit complexity and the recovery of primal and dual data from the approximation argument in Theorem 24. The specification constrains only the outputs and their witnesses, allowing any ordering of the enlarged market.
--
--   **Formalization Note** The modified market uses the mission's corrected copy bound, e.g. $k=5n^9$ at equality in the step bound. The small-size branch explicitly specifies a uniform allocation to handle sizes at which $3/n$ exceeds the desired tolerance. The time bound for $G$ is polynomial in the combined length of the input and answer, with no promise on the answer length.
-- source:
--   Tröbst and Vazirani, https://arxiv.org/pdf/2402.08851v6, §2.2, Steps 1–2 (pp. 8–10), Step 5 and proof of Theorem 8 (p. 14).

import Definitions.hex_6a.hex_db.Def_CardinalMatching_EFPO
import Definitions.hex_5f.hex_5b.Def_CardinalMatching_ModParams_IsStep2Context
import Definitions.hex_56.hex_fe.Def_CardinalMatching_ModParams_xhat
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

namespace CardinalMatching

theorem modified_market_algorithms :
    ∃ (F : List Bool → List Bool) (G : List (Option (Bool ⊕ Bool)) → List Bool),
      CookPvsNP.PolyTimeComputable F ∧ CookPvsNP.PolyTimeComputable G ∧
      ∀ (n : ℕ) (u : Fin n → Fin n → ℚ), 1 ≤ n → (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) →
        let s := encRatMatrix n u
        EFPO.valid (F s) ∧ ∀ t, EFPO.answer (F s) t →
          ∃ (y : Fin n → Fin n → ℚ) (r : Fin n → ℚ),
            G (s.map (some ∘ Sum.inl) ++ none :: t.map (some ∘ Sum.inr)) =
              encRatMatrix n y ++ encRatVec n r ∧
            ((n ≤ 3 ∧ (∀ i j, y i j = 1 / (n : ℚ)) ∧ ∀ j, r j = 0) ∨
             ∃ (P : ModParams n) (x : P.Agent → P.Good → ℝ)
               (α : P.Agent → ℝ) (p : P.Good → ℝ) (q : P.Agent → ℝ),
               4 ≤ n ∧ P.u = (fun i j => (u i j : ℝ)) ∧
               P.IsStep2Context x α p q ∧ P.IsRescaled x α q ∧
               P.ε ≤ 1 / (5 * (n : ℝ) ^ 5) ∧
               (fun i j => (y i j : ℝ)) = P.xhat x ∧ (fun j => (r j : ℝ)) = P.phat p) := by sorry

end CardinalMatching
