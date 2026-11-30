-- Prove2me | Theorems.hex_c5.hex_0a.Thm_CountingLinExt33_state_count
-- name    : CountingLinExt33.state_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:25:53.809297+00:00
-- url     : https://prove2.me/theorems/c50a3f1f-a39a-4c24-a2c8-3b9942e2d736
-- title:
--   §5 — over all patterns there are at most $2^{r}J_C\binom{b+2s+1}{2s+1}$ states
-- statement:
--   Let $B$ be an antichain of $P$, $R=N_{G(P)}(B)$, $C=V\setminus(B\cup R)$, $b=|B|$, $r=|R|$, $s=|Y|$, and let $C_1,\dots,C_t$ be a partition of $C$ into star blocks (blocks containing a spanning star with $1$ to $5$ leaves in $G(P)$), with $J_C=\prod_i|\mathcal I(P[C_i])|$. The total number of states of the deadline dynamic program across all compatible patterns satisfies
--   $$\#\{\text{states over all patterns}\}\le 2^{r-s}J_C\sum_{m_0+\dots+m_s=b}(m_0+1)\prod_{i=1}^{s}(m_i+2)\le 2^{r}J_C\binom{b+2s+1}{2s+1}.$$
--
--   **Formalization Note** The Lean statement gives the two upper bounds on the number of states as two inequalities.
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), §5, p. 9 (proof of Theorem 1, the first display)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem state_count (n : ℕ) (P : PartialOrder (Fin n)) (B R C : Finset (Fin n))
    (hB : Antichain P B) (hR : R = graphNeighbors (comparability P) B)
    (hC : C = Finset.univ \ (B ∪ R))
    (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks) :
    totalStates P B ≤
      2 ^ (R.card - (upperCore P B).card) * blockIdealProduct P blocks *
        stateSum B.card (upperCore P B).card ∧
    totalStates P B ≤
      2 ^ R.card * blockIdealProduct P blocks *
        Nat.choose (B.card + 2 * (upperCore P B).card + 1) (2 * (upperCore P B).card + 1) := by sorry

end CountingLinExt33
