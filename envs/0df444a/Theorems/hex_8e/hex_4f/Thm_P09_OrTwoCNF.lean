-- Prove2me | Theorems.hex_8e.hex_4f.Thm_P09_OrTwoCNF
-- name    : P09_OrTwoCNF
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:56:14.087055+00:00
-- url     : https://prove2.me/theorems/8e4f31d1-1309-585d-bfd2-70b1a5a06046
-- title:
--   The minimum violation budget for a projected 2-CNF representation of three-input OR is one
-- statement:
--   For every finite list of binary clauses on three Boolean inputs and arbitrarily many auxiliary bits, the input triples admitting a zero-violation extension are closed under coordinatewise majority. Thus no such projection at budget zero equals three-input OR, and any natural budget representing it is at least one. A specified six-clause formula with one auxiliary bit has minimum cost 1 on nonzero inputs and 2 on 000, so its projection at budget 1 is exactly OR. A second eight-entry formula, in which a unit clause occurs twice, has minimum cost 2 on nonzero inputs and 3 on 000, and represents OR at budget 2.
-- source:
--   Combined P09 six-clause and repeated-unit OR constructions with a majority-closure proof for arbitrary existential projections at zero budget.

import Definitions.hex_3f.hex_e4.Def_P09_OrTwoCNFModel

theorem P09_OrTwoCNF : OrTwoCNF.Statement := by sorry
