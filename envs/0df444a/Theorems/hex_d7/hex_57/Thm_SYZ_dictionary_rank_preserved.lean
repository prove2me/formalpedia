-- Prove2me | Theorems.hex_d7.hex_57.Thm_SYZ_dictionary_rank_preserved
-- name    : SYZ.dictionary_rank_preserved
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T16:41:03.784437+00:00
-- url     : https://prove2.me/theorems/d7572cdd-9006-4d9c-9e99-488dbdaaafab
-- title:
--   The mirror dictionary preserves the rank bookkeeping
-- statement:
--   The mirror dictionary preserves the rank bookkeeping: objRank (mirrorObj o) = objRank o for every dictionary object o - 'a Lagrangian multisection (a union of k Lagrangian sections) should be mirror dual to a rank k vector bundle on the mirror manifold', while the rank-free objects pair with each other (torus fibres with skyscraper sheaves, 'torsion sheaves supported on points').  Proof route: four-way case analysis tracking the rank/degree field through each case.
-- source:
--   Wikipedia, SYZ conjecture, https://en.wikipedia.org/wiki/SYZ_conjecture (source of the quoted statements, reproduced verbatim in the definition file) ('a Lagrangian multisection (a union of k Lagrangian sections) should be mirror dual to a rank k vector bundle on the mirror manifold')

import Mathlib
import Definitions.hex_0d.hex_4c.Def_SYZ

/-!
The mirror dictionary preserves the rank bookkeeping: "a Lagrangian multisection (a
union of k Lagrangian sections) should be mirror dual to a rank k vector bundle on
the mirror manifold" — the rank of the mirror dual equals the degree/rank of the
original object, while the rank-free objects (torus fibres, skyscraper sheaves —
"torsion sheaves supported on points") pair with each other.
-/

namespace SYZ

theorem dictionary_rank_preserved (o : SYZ.DictionaryObj) :
    SYZ.objRank (SYZ.mirrorObj o) = SYZ.objRank o := by sorry

end SYZ
