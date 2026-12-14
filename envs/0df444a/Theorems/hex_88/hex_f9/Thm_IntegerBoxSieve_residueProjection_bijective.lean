-- Prove2me | Theorems.hex_88.hex_f9.Thm_IntegerBoxSieve_residueProjection_bijective
-- name    : IntegerBoxSieve.residueProjection_bijective
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:55:17.255536+00:00
-- url     : https://prove2.me/theorems/88f9d2ea-2e23-5b5b-a118-f31d6637e974
-- title:
--   Chinese remainder equivalence for residue projection
-- statement:
--   For a finite family of nonzero, pairwise coprime natural moduli, the projection from residues modulo their product to the indexed family of residue rings is bijective.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/IntegerBoxSieve.lean#L177-L199

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false

namespace IntegerBoxSieve





















/-- The residue projections for pairwise coprime moduli give the Chinese
remainder bijection. -/
theorem residueProjection_bijective {ι : Type*} (P : Finset ι) (m : ι → ℕ)
    (hm : ∀ p ∈ P, m p ≠ 0)
    (hc : Set.Pairwise (↑P : Set ι) fun p q => (m p).Coprime (m q)) :
    Function.Bijective (residueProjection P m) := by sorry









end IntegerBoxSieve
