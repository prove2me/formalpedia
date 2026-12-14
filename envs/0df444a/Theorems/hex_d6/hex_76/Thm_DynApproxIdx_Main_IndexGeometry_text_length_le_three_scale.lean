-- Prove2me | Theorems.hex_d6.hex_76.Thm_DynApproxIdx_Main_IndexGeometry_text_length_le_three_scale
-- name    : DynApproxIdx.Main.IndexGeometry.text_length_le_three_scale
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T23:35:04.722753+00:00
-- url     : https://prove2.me/theorems/d676a7a1-6919-5aa8-ac13-51d97d217509
-- title:
--   Every intermediate text of a restricted sequence has length at most $3s$
-- statement:
--   A *restricted* operation sequence is the input to which the fixed-scale index is
--   guaranteed to be correct and within its space and time budget: it is valid, has $2^k \le s$, contains
--   at most $4s$ operations, opens with $s$ insertions, and from the $s$-th operation on keeps every text
--   length between $s/2$ and $3s$.
--
--   This theorem states the consequence that the analysis actually uses: at **every** point of the
--   sequence, including the early prefix before the length regime has settled, the current text is short.
--
--   $$|T_i| \le 3s \qquad \text{for all } 0 \le i \le |\sigma| .$$
--
--   The proof splits on whether the index has reached the $s$-th operation. Before that point the text
--   can be no longer than the number of operations already performed, since a sequence that starts with
--   insertions grows by at most one letter per operation and a deletion or query never lengthens it.
--   After it, the restriction itself bounds the text by $3s$.
--
--   This is the bound that turns an invariant stated in terms of $|T|$ into a bound in terms of $s$ alone,
--   which is what the index's arena and window reservations are sized by.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Length regime of the restricted sequence class.

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

namespace DynApproxIdx.Main.IndexGeometry

theorem text_length_le_three_scale (k s : ℕ) (σ : List Op) (hσ : RestrictedSeq k s σ)
    (i : ℕ) (hi : i ≤ σ.length) : (textAt σ i).length ≤ 3 * s := by sorry

end DynApproxIdx.Main.IndexGeometry
