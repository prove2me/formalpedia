-- Prove2me | Theorems.hex_da.hex_58.Thm_SetCoverThreshold_MaxCover_MCT_mealy_polyTime
-- name    : SetCoverThreshold.MaxCover.MCT.mealy_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:26.002714+00:00
-- url     : https://prove2.me/theorems/da58f387-f6b5-5e8c-9202-907cab81d11a
-- title:
--   Mealy transducers are polynomial-time computable on Cook machines
-- statement:
--   Let $A$, $B$ and $Q$ be finite alphabets/state sets and let $\delta : Q\times A\to Q\times B^*$ be the transition function of a **Mealy transducer** with initial state $q_0$: reading the input $a_1a_2\cdots a_n$ it runs through states $q_0,q_1,\dots$ with $(q_{t},w_t)=\delta(q_{t-1},a_t)$ and outputs the concatenation $w_1w_2\cdots w_n$. Then the map
--
--   $$a_1\cdots a_n\;\longmapsto\; w_1\cdots w_n$$
--
--   is polynomial-time computable by a one-tape Turing machine in the sense of Cook.
--
--   Such transducers translate between alphabets (letter-by-letter codes and their decoders), which is how the reduction of §5 moves between the CNF alphabet, bits, and the three-letter alphabet in which max $k$-cover instances are written.
-- source:
--   Cook, The P versus NP problem (Appendix, one-tape machines); used in Feige 1998, p. 649, proof of Theorem 5.3

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit

namespace SetCoverThreshold.MaxCover.MCT

open CookPvsNP

theorem mealy_polyTime {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q] [DecidableEq A]
    [DecidableEq B] [DecidableEq Q] (δ : Q → A → Q × List B) (q₀ : Q) :
    PolyTimeComputable (mealy δ q₀) := by sorry

end SetCoverThreshold.MaxCover.MCT
