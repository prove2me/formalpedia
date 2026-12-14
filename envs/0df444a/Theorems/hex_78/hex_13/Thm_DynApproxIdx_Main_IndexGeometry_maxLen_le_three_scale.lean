-- Prove2me | Theorems.hex_78.hex_13.Thm_DynApproxIdx_Main_IndexGeometry_maxLen_le_three_scale
-- name    : DynApproxIdx.Main.IndexGeometry.maxLen_le_three_scale
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T23:54:26.209603+00:00
-- url     : https://prove2.me/theorems/78136f10-f308-5e68-9aba-d283f526996c
-- title:
--   The longest text of a restricted sequence is at most $3s$
-- statement:
--   $\mathsf{maxLen}$ is the length of the longest text that a restricted operation sequence ever
--   passes through, taking the initial text length $2^k$ into account. For a sequence drawn from the
--   restricted class with parameters $k$ and $s$,
--
--   $$\mathsf{maxLen}\ k\ \sigma \le 3s .$$
--
--   "
--   So the index never has to cope with a text longer than three times the scale parameter, whatever the
--   sequence does. This is the bound that the arena, window and cell reservations are all expressed in:
--   every quantity of the form $\mathsf{maxLen} + \text{constant}$ is thereby a multiple of $s$ alone.
--   The proof is a maximum over the intermediate texts, each of which is at most $3s$ by the length
--   regime of the restricted class, together with the seed $2^k \le s$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Length regime of the restricted sequence class.

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

open DynApproxIdx.Main

namespace DynApproxIdx.Main.IndexGeometry

theorem maxLen_le_three_scale (k s : ℕ) (σ : List Op) (hσ : RestrictedSeq k s σ) :
    maxLen k σ ≤ 3 * s := by sorry

end DynApproxIdx.Main.IndexGeometry
